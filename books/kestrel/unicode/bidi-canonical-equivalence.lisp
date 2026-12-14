; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-display")
(include-book "normalization")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ bidi-canonical-equivalence
  :parents (bidirectional-algorithm)
  :short "The Unicode Bidirectional Algorithm
          on canonically equivalent texts."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #9, Section 3.2] says that
     the bidirectional classes of a few characters were set
     so that the algorithm preserves canonical equivalence:
     two canonically equivalent texts
     are to come out of it in equivalent orders.
     [Stability, Property Value Stability] says of the properties
     @('Bidi_Class') and @('Bidi_Mirrored')
     that their values preserve canonical equivalence.")
   (xdoc::p
    "What holds of the classes is in
     @(see bidi-class-of-canonical-decomposition):
     a code point has the class of the first code point
     of its canonical decomposition,
     and each other code point of that decomposition
     has the class @('NSM') (@('Nonspacing_Mark')) or that same class.
     This holds of every code point from Unicode 18.0.0 on;
     in the two versions before, it fails for three Balinese vowel signs,
     and Unicode 18.0.0 changes three classes so that it holds.")
   (xdoc::p
    "That does not make the algorithm preserve canonical equivalence.
     Two texts are also canonically equivalent
     when they differ in the order of two combining marks
     that have different combining classes [Unicode, D108, D109],
     and some combining marks have the class @('L') (@('Left_To_Right')),
     not @('NSM').
     After a right-to-left letter,
     a mark of class @('NSM') takes the direction of that letter (rule W1),
     and a mark of class @('L') starts text from left to right;
     so the order of the two marks decides
     which of them stays with the letter.
     @(see bidi-display-of-canonical-equivalents-example)
     has two such texts, with their levels and how they are displayed.")
   (xdoc::p
    "What holds of @('Bidi_Mirrored') is in
     @(see bidi-mirrored-of-canonical-decomposition):
     a code point has the property exactly when
     the first code point of its canonical decomposition has it,
     except for six symbols,
     which have the property and whose decompositions do not;
     and no other code point of a canonical decomposition has it.
     So rule L4, which draws a character
     with @('Bidi_Mirrored') as its mirror image,
     does not preserve canonical equivalence:
     it mirrors each of the six symbols and not its decomposition.
     Nor does it when it replaces a character
     by its @('Bidi_Mirroring_Glyph') as @(tsee bidi-display) does:
     see @(see bidi-mirroring-of-canonical-equivalents-example).
     That replacement and canonical decomposition commute
     on every code point but nine:
     see @(see bidi-mirroring-glyph-of-canonical-decomposition)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-class-of-canonical-decomposition
  :short "A code point has the bidirectional class
          of the first code point of its canonical decomposition,
          and the other code points of that decomposition
          have the class @('NSM') or that class:
          for every code point from Unicode 18.0.0 on,
          and for all but three before."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is checked on every code point, for each version.
     An example of the second case is a precomposed Hangul syllable,
     whose class is @('L') and whose jamo all have the class @('L').")
   (xdoc::p
    "The three code points are Balinese vowel signs:
     U+1B3B, U+1B3D and U+1B43.
     Each is canonically equivalent to another vowel sign,
     which is U+1B3A, U+1B3C or U+1B42,
     followed by U+1B35 BALINESE VOWEL SIGN TEDUNG.
     In Unicode 16.0.0 and 17.0.0 the three have the class @('L'),
     and the first code points of their decompositions
     have the class @('NSM').
     Unicode 18.0.0 gives the class @('L') to those first code points."))

  ;; The code points of a list have the class NSM or a given class.

  (local
   (define class-or-mark-listp ((cps code-point-listp)
                                (class bidi-class-p)
                                (ver versionp))
     :returns (yes/no booleanp)
     (or (endp cps)
         (and (b* ((class1 (code-point-bidi-class (car cps) ver)))
                (or (equal (bidi-class-kind class1) :nonspacing-mark)
                    (equal class1 (bidi-class-fix class))))
              (class-or-mark-listp (cdr cps) class ver)))
     :hooks nil

     ///

     (fty::deffixequiv class-or-mark-listp
       :args ((cps code-point-listp) (class bidi-class-p) (ver versionp))
       :hints (("Goal"
                :induct (class-or-mark-listp cps class ver)
                :expand ((class-or-mark-listp (code-point-list-fix cps)
                                              class
                                              ver))
                :in-theory (enable class-or-mark-listp))))

     (defrule class-when-member-equal-and-class-or-mark-listp
       (implies (and (class-or-mark-listp cps class ver)
                     (member-equal c cps))
                (b* ((class1 (code-point-bidi-class c ver)))
                  (or (equal (bidi-class-kind class1) :nonspacing-mark)
                      (equal class1 (bidi-class-fix class)))))
       :rule-classes nil
       :induct t
       :enable member-equal)))

  (local
   (define class-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((class (code-point-bidi-class cp ver))
          (decomposition (decomposition cp nil ver)))
       (or (and (member-equal (code-point-fix cp) '(#x1B3B #x1B3D #x1B43))
                (not (version<= (version-v18.0.0) ver)))
           (and (equal (code-point-bidi-class (car decomposition) ver)
                       class)
                (class-or-mark-listp (cdr decomposition) class ver))))
     :hooks (:fix)))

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

  (defrulel class-ok-holds
    (class-ok cp ver)
    :use (:instance
          class-ok-when-member-equal-of-class-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver))))

  (defruled code-point-bidi-class-of-car-of-canonical-decomposition
    (implies (or (version<= (version-v18.0.0) ver)
                 (not (member-equal (code-point-fix cp)
                                    '(#x1B3B #x1B3D #x1B43))))
             (equal (code-point-bidi-class (car (decomposition cp nil ver))
                                           ver)
                    (code-point-bidi-class cp ver)))
    :enable class-ok
    :disable class-ok-holds
    :use class-ok-holds)

  (defrule code-point-bidi-class-when-in-cdr-of-canonical-decomposition
    (implies (and (or (version<= (version-v18.0.0) ver)
                      (not (member-equal (code-point-fix cp)
                                         '(#x1B3B #x1B3D #x1B43))))
                  (member-equal c (cdr (decomposition cp nil ver))))
             (b* ((class (code-point-bidi-class c ver)))
               (or (equal (bidi-class-kind class) :nonspacing-mark)
                   (equal class (code-point-bidi-class cp ver)))))
    :rule-classes nil
    :enable class-ok
    :disable class-ok-holds
    :use (class-ok-holds
          (:instance class-when-member-equal-and-class-or-mark-listp
                     (cps (cdr (decomposition cp nil ver)))
                     (class (code-point-bidi-class cp ver)))))

  (defrulel bidi-class-of-balinese-vowel-signs-at-version-fix
    (b* ((ver (version-fix ver))
         (first-class (if (version<= (version-v18.0.0) ver)
                          :left-to-right
                        :nonspacing-mark)))
      (and (equal (decomposition #x1B3B nil ver) '(#x1B3A #x1B35))
           (equal (decomposition #x1B3D nil ver) '(#x1B3C #x1B35))
           (equal (decomposition #x1B43 nil ver) '(#x1B42 #x1B35))
           (equal (bidi-class-kind (code-point-bidi-class #x1B3B ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3D ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B43 ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3A ver))
                  first-class)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3C ver))
                  first-class)
           (equal (bidi-class-kind (code-point-bidi-class #x1B42 ver))
                  first-class)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-class-of-balinese-vowel-signs
    (b* ((first-class (if (version<= (version-v18.0.0) ver)
                          :left-to-right
                        :nonspacing-mark)))
      (and (equal (decomposition #x1B3B nil ver) '(#x1B3A #x1B35))
           (equal (decomposition #x1B3D nil ver) '(#x1B3C #x1B35))
           (equal (decomposition #x1B43 nil ver) '(#x1B42 #x1B35))
           (equal (bidi-class-kind (code-point-bidi-class #x1B3B ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3D ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B43 ver))
                  :left-to-right)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3A ver))
                  first-class)
           (equal (bidi-class-kind (code-point-bidi-class #x1B3C ver))
                  first-class)
           (equal (bidi-class-kind (code-point-bidi-class #x1B42 ver))
                  first-class)))
    :rule-classes nil
    :use bidi-class-of-balinese-vowel-signs-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-mirrored-of-canonical-decomposition
  :short "A code point has @('Bidi_Mirrored') exactly when
          the first code point of its canonical decomposition has it,
          with six exceptions,
          and no other code point of that decomposition has it."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is checked on every code point, for each version.
     An example is U+226E NOT LESS-THAN,
     which is canonically equivalent to U+003C LESS-THAN SIGN
     followed by U+0338 COMBINING LONG SOLIDUS OVERLAY:
     U+226E and U+003C have the property, and U+0338 does not.")
   (xdoc::p
    "The six exceptions are symbols that have the property,
     each canonically equivalent to a symbol that does not have it
     followed by U+0338:")
   (xdoc::ul
    (xdoc::li "U+2224 DOES NOT DIVIDE, to U+2223 DIVIDES;")
    (xdoc::li "U+2226 NOT PARALLEL TO, to U+2225 PARALLEL TO;")
    (xdoc::li "U+2260 NOT EQUAL TO, to U+003D EQUALS SIGN;")
    (xdoc::li "U+2262 NOT IDENTICAL TO, to U+2261 IDENTICAL TO;")
    (xdoc::li "U+226D NOT EQUIVALENT TO, to U+224D EQUIVALENT TO;")
    (xdoc::li "U+2ADC FORKING, to U+2ADD NONFORKING."))
   (xdoc::p
    "The slash of each of the six leans one way,
     and its mirror image leans the other way;
     the symbol under the slash is its own mirror image.
     So at a right-to-left level, rule L4 [UAX #9, rule L4]
     mirrors the symbol and not its decomposition,
     which is canonically equivalent to it.
     The last theorem has the properties of the twelve symbols
     and of the slash."))

  ;; No code point of a list has Bidi_Mirrored.

  (local
   (define none-mirrored-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (or (endp cps)
         (and (not (bidi-mirrored-p (car cps) ver))
              (none-mirrored-p (cdr cps) ver)))
     :hooks nil

     ///

     (fty::deffixequiv none-mirrored-p
       :args ((cps code-point-listp) (ver versionp))
       :hints (("Goal"
                :induct (none-mirrored-p cps ver)
                :expand ((none-mirrored-p (code-point-list-fix cps) ver))
                :in-theory (enable none-mirrored-p))))

     (defrule not-bidi-mirrored-p-when-member-equal-and-none-mirrored-p
       (implies (and (none-mirrored-p cps ver)
                     (member-equal c cps))
                (not (bidi-mirrored-p c ver)))
       :induct t
       :enable member-equal)))

  (local
   (define mirrored-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((decomposition (decomposition cp nil ver)))
       (and (or (equal (bidi-mirrored-p (car decomposition) ver)
                       (bidi-mirrored-p cp ver))
                (and (member-equal (code-point-fix cp)
                                   '(#x2224 #x2226 #x2260
                                     #x2262 #x226D #x2ADC))
                     t))
            (none-mirrored-p (cdr decomposition) ver)))
     :hooks (:fix)))

  (local
   (std::deflist mirrored-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (mirrored-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel mirrored-ok-listp-of-all-code-points
    (mirrored-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable mirrored-ok-listp-of-cons)

  (defrulel mirrored-ok-holds
    (mirrored-ok cp ver)
    :use (:instance
          mirrored-ok-when-member-equal-of-mirrored-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver))))

  (defruled bidi-mirrored-p-of-car-of-canonical-decomposition
    (implies (not (member-equal (code-point-fix cp)
                                '(#x2224 #x2226 #x2260
                                  #x2262 #x226D #x2ADC)))
             (equal (bidi-mirrored-p (car (decomposition cp nil ver)) ver)
                    (bidi-mirrored-p cp ver)))
    :enable mirrored-ok
    :disable mirrored-ok-holds
    :use mirrored-ok-holds)

  (defrule not-bidi-mirrored-p-when-in-cdr-of-canonical-decomposition
    (implies (member-equal c (cdr (decomposition cp nil ver)))
             (not (bidi-mirrored-p c ver)))
    :enable mirrored-ok
    :disable mirrored-ok-holds
    :use mirrored-ok-holds)

  (defrulel bidi-mirrored-of-negated-symbols-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (decomposition #x2224 nil ver) '(#x2223 #x0338))
           (equal (decomposition #x2226 nil ver) '(#x2225 #x0338))
           (equal (decomposition #x2260 nil ver) '(#x003D #x0338))
           (equal (decomposition #x2262 nil ver) '(#x2261 #x0338))
           (equal (decomposition #x226D nil ver) '(#x224D #x0338))
           (equal (decomposition #x2ADC nil ver) '(#x2ADD #x0338))
           (bidi-mirrored-p #x2224 ver)
           (bidi-mirrored-p #x2226 ver)
           (bidi-mirrored-p #x2260 ver)
           (bidi-mirrored-p #x2262 ver)
           (bidi-mirrored-p #x226D ver)
           (bidi-mirrored-p #x2ADC ver)
           (not (bidi-mirrored-p #x2223 ver))
           (not (bidi-mirrored-p #x2225 ver))
           (not (bidi-mirrored-p #x003D ver))
           (not (bidi-mirrored-p #x2261 ver))
           (not (bidi-mirrored-p #x224D ver))
           (not (bidi-mirrored-p #x2ADD ver))
           (not (bidi-mirrored-p #x0338 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-mirrored-of-negated-symbols
    (and (equal (decomposition #x2224 nil ver) '(#x2223 #x0338))
         (equal (decomposition #x2226 nil ver) '(#x2225 #x0338))
         (equal (decomposition #x2260 nil ver) '(#x003D #x0338))
         (equal (decomposition #x2262 nil ver) '(#x2261 #x0338))
         (equal (decomposition #x226D nil ver) '(#x224D #x0338))
         (equal (decomposition #x2ADC nil ver) '(#x2ADD #x0338))
         (bidi-mirrored-p #x2224 ver)
         (bidi-mirrored-p #x2226 ver)
         (bidi-mirrored-p #x2260 ver)
         (bidi-mirrored-p #x2262 ver)
         (bidi-mirrored-p #x226D ver)
         (bidi-mirrored-p #x2ADC ver)
         (not (bidi-mirrored-p #x2223 ver))
         (not (bidi-mirrored-p #x2225 ver))
         (not (bidi-mirrored-p #x003D ver))
         (not (bidi-mirrored-p #x2261 ver))
         (not (bidi-mirrored-p #x224D ver))
         (not (bidi-mirrored-p #x2ADD ver))
         (not (bidi-mirrored-p #x0338 ver)))
    :rule-classes nil
    :use bidi-mirrored-of-negated-symbols-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-mirroring-glyph-of-canonical-decomposition
  :short "Rule L4 and canonical decomposition commute
          on every code point but nine."
  :long
  (xdoc::topstring
   (xdoc::p
    "At a right-to-left level, @(tsee bidi-display) puts
     the mirroring glyph of a code point in its place, if it has one
     [UAX #9, rule L4]: see @(tsee bidi-mirror-code-point).
     For every code point but nine,
     the canonical decomposition of the code point put in its place
     is the canonical decomposition of the code point
     with each of its code points put in that way
     (see @(tsee decomposition)).
     This is checked on every code point, for each version.")
   (xdoc::p
    "Two of the nine have a mirroring glyph:
     U+2224 DOES NOT DIVIDE and its mirroring glyph,
     U+2AEE DOES NOT DIVIDE WITH REVERSED NEGATION SLASH,
     which has no decomposition
     (see @(see bidi-mirroring-of-canonical-equivalents-example)).
     The other seven have none,
     and the first code point of their decompositions has one:
     U+2241 NOT TILDE,
     U+2244 NOT ASYMPTOTICALLY EQUAL TO,
     U+2247 NEITHER APPROXIMATELY NOR ACTUALLY EQUAL TO,
     U+22AC DOES NOT PROVE,
     U+22AD NOT TRUE,
     U+22AE DOES NOT FORCE
     and U+22AF NEGATED DOUBLE VERTICAL BAR DOUBLE RIGHT TURNSTILE.
     For example, U+2241 is canonically equivalent to
     U+223C TILDE OPERATOR followed by
     U+0338 COMBINING LONG SOLIDUS OVERLAY,
     and the mirroring glyph of U+223C is U+223D REVERSED TILDE:
     rule L4 leaves U+2241 as it is,
     and changes its decomposition to U+223D followed by U+0338."))

  (local
   (define glyph-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp)))
       (cond ((member-equal cp '(#x2224 #x2AEE))
              (and (code-point-bidi-mirroring-glyph cp ver) t))
             ((member-equal cp '(#x2241 #x2244 #x2247
                                 #x22AC #x22AD #x22AE #x22AF))
              (and (not (code-point-bidi-mirroring-glyph cp ver))
                   (code-point-bidi-mirroring-glyph
                    (car (decomposition cp nil ver)) ver)
                   t))
             (t (equal (decomposition (bidi-mirror-code-point cp ver)
                                      nil
                                      ver)
                       (bidi-mirror-code-points (decomposition cp nil ver)
                                                ver)))))
     :hooks (:fix)))

  (local
   (std::deflist glyph-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (glyph-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel glyph-ok-listp-of-all-code-points
    (glyph-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable glyph-ok-listp-of-cons)

  (defrulel glyph-ok-holds
    (glyph-ok cp ver)
    :rule-classes nil
    :use (:instance glyph-ok-when-member-equal-of-glyph-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule decomposition-of-bidi-mirror-code-point
    (implies (not (member-equal (code-point-fix cp)
                                '(#x2224 #x2AEE
                                  #x2241 #x2244 #x2247
                                  #x22AC #x22AD #x22AE #x22AF)))
             (equal (decomposition (bidi-mirror-code-point cp ver) nil ver)
                    (bidi-mirror-code-points (decomposition cp nil ver)
                                             ver)))
    :enable glyph-ok
    :use glyph-ok-holds)

  (defrule code-point-bidi-mirroring-glyph-of-car-of-decomposition
    (implies (member-equal (code-point-fix cp)
                           '(#x2241 #x2244 #x2247
                             #x22AC #x22AD #x22AE #x22AF))
             (and (not (code-point-bidi-mirroring-glyph cp ver))
                  (code-point-bidi-mirroring-glyph
                   (car (decomposition cp nil ver)) ver)))
    :rule-classes nil
    :enable glyph-ok
    :use glyph-ok-holds)

  (defrulel bidi-mirror-code-points-of-not-tilde-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (decomposition #x2241 nil ver) '(#x223C #x0338))
           (equal (bidi-mirror-code-point #x2241 ver) #x2241)
           (equal (bidi-mirror-code-points '(#x223C #x0338) ver)
                  '(#x223D #x0338))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-mirror-code-points-of-not-tilde
    (and (equal (decomposition #x2241 nil ver) '(#x223C #x0338))
         (equal (bidi-mirror-code-point #x2241 ver) #x2241)
         (equal (bidi-mirror-code-points '(#x223C #x0338) ver)
                '(#x223D #x0338)))
    :rule-classes nil
    :use bidi-mirror-code-points-of-not-tilde-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-display-of-canonical-equivalents-example
  :short "Two canonically equivalent texts
          that the algorithm does not display in equivalent ways."
  :long
  (xdoc::topstring
   (xdoc::p
    "The texts are two Hebrew letters,
     U+05D0 HEBREW LETTER ALEF and U+05D1 HEBREW LETTER BET,
     followed by two combining marks:
     U+1D165 MUSICAL SYMBOL COMBINING STEM,
     whose combining class is 216 and whose bidirectional class is @('L'),
     and U+0323 COMBINING DOT BELOW,
     whose combining class is 220 and whose bidirectional class is @('NSM').
     The two texts have the marks in the two orders,
     so they are canonically equivalent.")
   (xdoc::p
    "In a paragraph from left to right,
     when the stem comes first, it gets level 0,
     and the dot, which takes its direction from the stem, also does:
     the two marks are displayed after the two letters,
     away from the letter that they follow in the text.
     When the dot comes first, it takes its direction from U+05D1
     and gets level 1, and is displayed with that letter;
     the stem alone is displayed after the letters.
     The two displayed texts are not canonically equivalent.
     The same holds in a paragraph from right to left.")
   (xdoc::p
    "This is at odds with the statement of [UAX #9, Section 3.2]
     that two canonically equivalent texts
     come out of the algorithm in equivalent orders."))

  (defrulel bidi-display-of-canonical-equivalents-example-at-version-fix
    (b* ((ver (version-fix ver))
         (stem-first '(#x05D0 #x05D1 #x1D165 #x0323))
         (dot-first '(#x05D0 #x05D1 #x0323 #x1D165))
         (ltr (paragraph-direction-left-to-right))
         (rtl (paragraph-direction-right-to-left)))
      (and (canonical-equivalent-p stem-first dot-first ver)
           (equal (bidi-levels stem-first ltr ver) '(1 1 0 0))
           (equal (bidi-levels dot-first ltr ver) '(1 1 1 0))
           (equal (bidi-display stem-first ltr ver)
                  '(#x05D1 #x05D0 #x1D165 #x0323))
           (equal (bidi-display dot-first ltr ver)
                  '(#x05D1 #x0323 #x05D0 #x1D165))
           (not (canonical-equivalent-p (bidi-display stem-first ltr ver)
                                        (bidi-display dot-first ltr ver)
                                        ver))
           (not (canonical-equivalent-p (bidi-display stem-first rtl ver)
                                        (bidi-display dot-first rtl ver)
                                        ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-display-of-canonical-equivalents-example
    (b* ((stem-first '(#x05D0 #x05D1 #x1D165 #x0323))
         (dot-first '(#x05D0 #x05D1 #x0323 #x1D165))
         (ltr (paragraph-direction-left-to-right))
         (rtl (paragraph-direction-right-to-left)))
      (and (canonical-equivalent-p stem-first dot-first ver)
           (equal (bidi-levels stem-first ltr ver) '(1 1 0 0))
           (equal (bidi-levels dot-first ltr ver) '(1 1 1 0))
           (equal (bidi-display stem-first ltr ver)
                  '(#x05D1 #x05D0 #x1D165 #x0323))
           (equal (bidi-display dot-first ltr ver)
                  '(#x05D1 #x0323 #x05D0 #x1D165))
           (not (canonical-equivalent-p (bidi-display stem-first ltr ver)
                                        (bidi-display dot-first ltr ver)
                                        ver))
           (not (canonical-equivalent-p (bidi-display stem-first rtl ver)
                                        (bidi-display dot-first rtl ver)
                                        ver))))
    :rule-classes nil
    :use bidi-display-of-canonical-equivalents-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-mirroring-of-canonical-equivalents-example
  :short "Two canonically equivalent texts
          of which rule L4 changes one and not the other."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+2224 DOES NOT DIVIDE is canonically equivalent to
     U+2223 DIVIDES followed by U+0338 COMBINING LONG SOLIDUS OVERLAY.
     Its @('Bidi_Mirroring_Glyph') is
     U+2AEE DOES NOT DIVIDE WITH REVERSED NEGATION SLASH,
     which has no decomposition;
     U+2223 and U+0338 have no mirroring glyph.
     So between two Hebrew letters, where the level is 1,
     @(tsee bidi-display) replaces U+2224 by U+2AEE
     and leaves U+2223 and U+0338 as they are:
     the slash leans one way in one displayed text
     and the other way in the other.
     The two displayed texts are not canonically equivalent."))

  (defrulel bidi-mirroring-of-canonical-equivalents-example-at-version-fix
    (b* ((ver (version-fix ver))
         (composed '(#x05D0 #x2224 #x05D1))
         (decomposed '(#x05D0 #x2223 #x0338 #x05D1))
         (ltr (paragraph-direction-left-to-right)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-display composed ltr ver)
                  '(#x05D1 #x2AEE #x05D0))
           (equal (bidi-display decomposed ltr ver)
                  '(#x05D1 #x2223 #x0338 #x05D0))
           (not (canonical-equivalent-p (bidi-display composed ltr ver)
                                        (bidi-display decomposed ltr ver)
                                        ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-mirroring-of-canonical-equivalents-example
    (b* ((composed '(#x05D0 #x2224 #x05D1))
         (decomposed '(#x05D0 #x2223 #x0338 #x05D1))
         (ltr (paragraph-direction-left-to-right)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-display composed ltr ver)
                  '(#x05D1 #x2AEE #x05D0))
           (equal (bidi-display decomposed ltr ver)
                  '(#x05D1 #x2223 #x0338 #x05D0))
           (not (canonical-equivalent-p (bidi-display composed ltr ver)
                                        (bidi-display decomposed ltr ver)
                                        ver))))
    :rule-classes nil
    :use bidi-mirroring-of-canonical-equivalents-example-at-version-fix))
