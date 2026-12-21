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
(include-book "bidi-insertion")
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
     and Unicode 18.0.0 changes three classes so that it holds.
     @(see bidi-balinese-canonical-equivalents-example)
     has two texts that the algorithm displays in canonically equivalent ways
     only from Unicode 18.0.0 on.")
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
     see @(see bidi-mirroring-glyph-of-canonical-decomposition).")
   (xdoc::p
    "Rule L2 does not preserve canonical equivalence either:
     at a right-to-left level,
     it reverses the jamo of the canonical decomposition
     of a precomposed Hangul syllable,
     and it leaves the syllable as it is
     (see @(see bidi-hangul-canonical-equivalents-example)).")
   (xdoc::p
    "Under three conditions,
     the algorithm displays canonically equivalent texts
     in canonically equivalent ways,
     and each of the examples above breaks one of them
     (in Unicode 16.0.0 and 17.0.0 for the Balinese vowel sign):
     see @(see bidi-canonical-equivalence-theorem)."))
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

(defsection bidi-non-starters-are-marks
  :short "Every non-starter is a combining mark,
          and no combining mark has a mirroring glyph."
  :long
  (xdoc::topstring
   (xdoc::p
    "A non-starter is a code point
     whose @('Canonical_Combining_Class') is not 0
     (see @(tsee starter-p));
     a combining mark is one whose @('General_Category') is
     @('Nonspacing_Mark'), @('Spacing_Mark') or @('Enclosing_Mark')
     (see @(tsee bidi-combining-mark-p)).
     So rule L3 keeps the non-starters of a text
     after the character before them [UAX #9, rule L3],
     and rule L4 does not change them [UAX #9, rule L4].
     This is checked on every code point, for each version."))

  (local
   (define mark-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (or (starter-p cp ver)
              (bidi-combining-mark-p cp ver))
          (not (and (bidi-combining-mark-p cp ver)
                    (code-point-bidi-mirroring-glyph cp ver))))
     :hooks (:fix)))

  (local
   (std::deflist mark-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (mark-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel mark-ok-listp-of-all-code-points
    (mark-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable mark-ok-listp-of-cons)

  (defrulel mark-ok-holds
    (mark-ok cp ver)
    :use (:instance mark-ok-when-member-equal-of-mark-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule bidi-combining-mark-p-when-not-starter-p
    (implies (not (starter-p cp ver))
             (bidi-combining-mark-p cp ver))
    :enable mark-ok
    :disable mark-ok-holds
    :use mark-ok-holds)

  (defrule code-point-bidi-mirroring-glyph-when-bidi-combining-mark-p
    (implies (bidi-combining-mark-p cp ver)
             (not (code-point-bidi-mirroring-glyph cp ver)))
    :enable mark-ok
    :disable mark-ok-holds
    :use mark-ok-holds))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-paragraph-separators-of-canonical-decompositions
  :short "A paragraph separator is a starter
          and its own canonical decomposition,
          and no other canonical decomposition has one."
  :long
  (xdoc::topstring
   (xdoc::p
    "A paragraph separator is a code point
     of class @('B') (@('Paragraph_Separator')),
     at which a paragraph ends [UAX #9, rule P1];
     a starter is a code point
     whose @('Canonical_Combining_Class') is 0 (see @(tsee starter-p)).
     So the paragraphs of a text in Normalization Form D
     are the paragraphs of the text, each in Normalization Form D.
     This is checked on every code point, for each version."))

  ;; No code point of a list is a paragraph separator.

  (local
   (define no-separator-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (or (endp cps)
         (and (not (equal (bidi-class-kind
                           (code-point-bidi-class (car cps) ver))
                          :paragraph-separator))
              (no-separator-p (cdr cps) ver)))
     :hooks nil

     ///

     (fty::deffixequiv no-separator-p
       :args ((cps code-point-listp) (ver versionp))
       :hints (("Goal"
                :induct (no-separator-p cps ver)
                :expand ((no-separator-p (code-point-list-fix cps) ver))
                :in-theory (enable no-separator-p))))

     (defrule not-separator-when-member-equal-and-no-separator-p
       (implies (and (no-separator-p cps ver)
                     (member-equal c cps))
                (not (equal (bidi-class-kind (code-point-bidi-class c ver))
                            :paragraph-separator)))
       :induct t
       :enable member-equal)))

  (local
   (define separator-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((full (decomposition cp nil ver)))
       (if (equal (bidi-class-kind (code-point-bidi-class cp ver))
                  :paragraph-separator)
           (and (starter-p cp ver)
                (equal full (list (code-point-fix cp))))
         (no-separator-p full ver)))
     :hooks (:fix)))

  (local
   (std::deflist separator-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (separator-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel separator-ok-listp-of-all-code-points
    (separator-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable separator-ok-listp-of-cons)

  (defrulel separator-ok-holds
    (separator-ok cp ver)
    :use (:instance separator-ok-when-member-equal-of-separator-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule starter-p-when-paragraph-separator
    (implies (equal (bidi-class-kind (code-point-bidi-class cp ver))
                    :paragraph-separator)
             (starter-p cp ver))
    :enable separator-ok
    :disable separator-ok-holds
    :use separator-ok-holds)

  (defrule decomposition-when-paragraph-separator
    (implies (equal (bidi-class-kind (code-point-bidi-class cp ver))
                    :paragraph-separator)
             (equal (decomposition cp nil ver)
                    (list (code-point-fix cp))))
    :enable separator-ok
    :disable separator-ok-holds
    :use separator-ok-holds)

  (defrule paragraph-separator-when-in-decomposition
    (implies (and (equal (bidi-class-kind (code-point-bidi-class c ver))
                         :paragraph-separator)
                  (member-equal c (decomposition cp nil ver)))
             (equal (bidi-class-kind (code-point-bidi-class cp ver))
                    :paragraph-separator))
    :rule-classes nil
    :enable separator-ok
    :disable separator-ok-holds
    :use (separator-ok-holds
          (:instance not-separator-when-member-equal-and-no-separator-p
                     (cps (decomposition cp nil ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist bidi-non-starters-nonspacing-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if every non-starter of a list of code points
          has the bidirectional class @('NSM') (@('Nonspacing_Mark'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "A non-starter is a code point
     whose @('Canonical_Combining_Class') is not 0
     (see @(tsee starter-p))."))
  (or (starter-p x ver)
      (equal (bidi-class-kind (code-point-bidi-class x ver))
             :nonspacing-mark))

  ///

  (fty::deffixequiv bidi-non-starters-nonspacing-p
    :args ((ver versionp))
    :hints (("Goal"
             :induct (len x)
             :in-theory (enable bidi-non-starters-nonspacing-p len)))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist bidi-chars-insertable-p (x base)
  :guard (and (bidi-char-listp x)
              (bidi-char-p base))
  :short "Check if each character of a list,
          as the Unicode Bidirectional Algorithm sees it,
          can be inserted right after another one
          (see @(tsee bidi-char-insertable-p))."
  (bidi-char-insertable-p x base))

;;;;;;;;;;;;;;;;;;;;

(define bidi-decomposition-insertable-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the canonical decomposition of a code point
          is, to the Unicode Bidirectional Algorithm,
          a character like the code point
          followed by characters that can be inserted after it."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the first code point of the canonical decomposition
     has the bidirectional class of the code point
     and the same role in bracket pairs
     (see @(tsee code-point-bidi-char)),
     and it is a combining mark exactly when the code point is
     (see @(tsee bidi-combining-mark-p));
     and if the decomposition has other code points,
     characters can be inserted after the code point
     (see @(tsee bidi-char-mark-base-p)),
     and each of those other code points
     can be inserted after the first one
     (see @(tsee bidi-char-insertable-p)).
     Then the algorithm gives the code points of the decomposition
     the level of the code point,
     and the other code points their levels:
     see @(see bidi-mark-insertion).")
   (xdoc::p
    "This holds of every code point from Unicode 18.0.0 on,
     and of all but three before:
     see @(see bidi-decompositions-insertable)."))
  (b* ((full (decomposition cp nil ver))
       (char (code-point-bidi-char cp ver))
       (first (code-point-bidi-char (car full) ver)))
    (and (equal first char)
         (equal (bidi-combining-mark-p (car full) ver)
                (bidi-combining-mark-p cp ver))
         (or (endp (cdr full))
             (and (bidi-char-mark-base-p char)
                  (bidi-chars-insertable-p
                   (code-points-to-bidi-chars (cdr full) ver)
                   first)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist bidi-decompositions-insertable-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if the canonical decomposition of each code point of a list
          is, to the Unicode Bidirectional Algorithm,
          a character like the code point
          followed by characters that can be inserted after it
          (see @(tsee bidi-decomposition-insertable-p))."
  (bidi-decomposition-insertable-p x ver)

  ///

  (fty::deffixequiv bidi-decompositions-insertable-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (len x)
             :in-theory (enable bidi-decompositions-insertable-p len)))))

;;;;;;;;;;;;;;;;;;;;

(defsection bidi-decompositions-insertable
  :short "The canonical decomposition of every code point
          is a character like it followed by characters
          that can be inserted after it,
          from Unicode 18.0.0 on and for all but three code points before."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee bidi-decomposition-insertable-p)
     and @(tsee bidi-decompositions-insertable-p).
     This is checked on every code point, for each version.
     The three code points are the Balinese vowel signs
     of @(see bidi-class-of-canonical-decomposition),
     whose class is not that of
     the first code point of their decompositions
     in Unicode 16.0.0 and 17.0.0."))

  (local
   (define insertable-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (and (member-equal (code-point-fix cp) '(#x1B3B #x1B3D #x1B43))
              (not (version<= (version-v18.0.0) ver)))
         (bidi-decomposition-insertable-p cp ver))
     :hooks (:fix)))

  (local
   (std::deflist insertable-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (insertable-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel insertable-ok-listp-of-all-code-points
    (insertable-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable insertable-ok-listp-of-cons)

  (defrulel insertable-ok-holds
    (insertable-ok cp ver)
    :use (:instance insertable-ok-when-member-equal-of-insertable-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defrule bidi-decomposition-insertable-p-when-not-balinese
    (implies (or (version<= (version-v18.0.0) ver)
                 (not (member-equal (code-point-fix cp)
                                    '(#x1B3B #x1B3D #x1B43))))
             (bidi-decomposition-insertable-p cp ver))
    :enable insertable-ok
    :disable insertable-ok-holds
    :use insertable-ok-holds)

  (defrule bidi-decompositions-insertable-p-when-not-balinese
    (implies (or (version<= (version-v18.0.0) ver)
                 (not (intersectp-equal (code-point-list-fix cps)
                                        '(#x1B3B #x1B3D #x1B43))))
             (bidi-decompositions-insertable-p cps ver))
    :induct (len cps)
    :enable (len intersectp-equal)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist bidi-combining-marks-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if every code point of a list is a combining mark
          (see @(tsee bidi-combining-mark-p))."
  (bidi-combining-mark-p x ver)

  ///

  (fty::deffixequiv bidi-combining-marks-p
    :args ((ver versionp))
    :hints (("Goal"
             :induct (len x)
             :in-theory (enable bidi-combining-marks-p len)))))

;;;;;;;;;;;;;;;;;;;;

(define bidi-right-to-left-decomposition-p ((cp code-point-p)
                                            (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point at a right-to-left level
          is displayed as its canonical decomposition is."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the code points of the canonical decomposition
     after the first one are combining marks,
     which rule L3 keeps after the first one [UAX #9, rule L3]
     (see @(tsee bidi-combining-mark-p));
     and the canonical decomposition of the code point
     that rule L4 puts in the place of the code point
     (see @(tsee bidi-mirror-code-point))
     is the canonical decomposition of the code points
     that it puts in the places of the code points
     of the canonical decomposition [UAX #9, rule L4].")
   (xdoc::p
    "This holds of every code point
     but the precomposed Hangul syllables and eleven others:
     see @(see bidi-right-to-left-decomposition-exceptions)."))
  (b* ((full (decomposition cp nil ver)))
    (and (bidi-combining-marks-p (cdr full) ver)
         (equal (decompose (bidi-mirror-code-points full ver) nil ver)
                (decomposition (bidi-mirror-code-point cp ver) nil ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel bidi-shown-char-list-fix-when-not-consp
  (implies (not (consp x))
           (equal (bidi-shown-char-list-fix x)
                  nil))
  :enable bidi-shown-char-list-fix)

(define bidi-right-to-left-decompositions-p ((shown bidi-shown-char-listp)
                                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every character of a list
          that is at a right-to-left level
          is displayed as its canonical decomposition is."
  :long
  (xdoc::topstring
   (xdoc::p
    "The characters are code points with their levels,
     as @(tsee bidi-arrange) gives them.
     A level is right-to-left when it is odd.
     See @(tsee bidi-right-to-left-decomposition-p)."))
  (or (endp shown)
      (and (b* (((bidi-shown-char char) (car shown)))
             (or (not (oddp char.level))
                 (bidi-right-to-left-decomposition-p char.code-point ver)))
           (bidi-right-to-left-decompositions-p (cdr shown) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection bidi-right-to-left-decomposition-exceptions
  :short "The code points that are not displayed at a right-to-left level
          as their canonical decompositions are."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee bidi-right-to-left-decomposition-p).
     The code points are the following,
     and this is checked on every code point, for each version.")
   (xdoc::ul
    (xdoc::li
     "The precomposed Hangul syllables,
      U+AC00 to U+D7A3 (see @(tsee hangul-syllable-p)):
      their canonical decompositions are jamo,
      which are not combining marks,
      so rule L2 displays them in the opposite order at a right-to-left level
      and rule L3 does not put them back.")
    (xdoc::li
     "Three vowel signs of the Kirat Rai script,
      U+16D68, U+16D69 and U+16D6A:
      their canonical decompositions are other vowel signs of the script,
      whose @('General_Category') is @('Other_Letter'),
      so they are not combining marks either.")
    (xdoc::li
     "The eight code points of
      @(see bidi-mirroring-glyph-of-canonical-decomposition)
      that have canonical decompositions:
      U+2224 DOES NOT DIVIDE, U+2241 NOT TILDE,
      U+2244 NOT ASYMPTOTICALLY EQUAL TO,
      U+2247 NEITHER APPROXIMATELY NOR ACTUALLY EQUAL TO,
      U+22AC DOES NOT PROVE, U+22AD NOT TRUE,
      U+22AE DOES NOT FORCE and
      U+22AF NEGATED DOUBLE VERTICAL BAR DOUBLE RIGHT TURNSTILE.
      The ninth, U+2AEE, is not an exception:
      it has no canonical decomposition,
      and rule L4 puts U+2224 in its place,
      so the two canonical decompositions
      that @(tsee bidi-right-to-left-decomposition-p) compares
      are both that of U+2224."))
   (xdoc::p
    "So rule L4 is the reason for eight of these code points,
     and rule L2 for the others."))

  (local
   (define exception-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (bidi-right-to-left-decomposition-p cp ver)
            (not (or (hangul-syllable-p (code-point-fix cp))
                     (member-equal (code-point-fix cp)
                                   '(#x2224 #x2241 #x2244 #x2247
                                     #x22AC #x22AD #x22AE #x22AF
                                     #x16D68 #x16D69 #x16D6A)))))
     :hooks (:fix)))

  (local
   (std::deflist exception-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (exception-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel exception-ok-listp-of-all-code-points
    (exception-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable exception-ok-listp-of-cons)

  (defrulel exception-ok-holds
    (exception-ok cp ver)
    :use (:instance exception-ok-when-member-equal-of-exception-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver))))

  (defruled bidi-right-to-left-decomposition-p-in-terms-of-exceptions
    (equal (bidi-right-to-left-decomposition-p cp ver)
           (not (or (hangul-syllable-p (code-point-fix cp))
                    (member-equal (code-point-fix cp)
                                  '(#x2224 #x2241 #x2244 #x2247
                                    #x22AC #x22AD #x22AE #x22AF
                                    #x16D68 #x16D69 #x16D6A)))))
    :enable exception-ok
    :disable exception-ok-holds
    :use exception-ok-holds))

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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-balinese-canonical-equivalents-example
  :short "Two canonically equivalent texts
          that the algorithm displays in equivalent ways
          only from Unicode 18.0.0 on."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+1B3B BALINESE VOWEL SIGN RA REPA TEDUNG is canonically equivalent to
     U+1B3A BALINESE VOWEL SIGN RA REPA
     followed by U+1B35 BALINESE VOWEL SIGN TEDUNG.
     The texts are U+05D0 HEBREW LETTER ALEF followed by one or the other,
     in a paragraph from right to left.")
   (xdoc::p
    "U+1B3B and U+1B35 have the class @('L') and get level 2.
     In Unicode 16.0.0 and 17.0.0, U+1B3A has the class @('NSM')
     (see @(see bidi-class-of-canonical-decomposition)),
     takes the direction of the Hebrew letter and gets level 1.
     So U+1B3B is displayed on the left of the letter,
     while U+1B35 is displayed on its left and U+1B3A on its right:
     the two displayed texts are not canonically equivalent.
     From Unicode 18.0.0 on, U+1B3A has the class @('L') and gets level 2,
     and the two displayed texts are canonically equivalent."))

  (defrulel bidi-balinese-canonical-equivalents-example-at-version-fix
    (b* ((ver (version-fix ver))
         (composed '(#x05D0 #x1B3B))
         (decomposed '(#x05D0 #x1B3A #x1B35))
         (rtl (paragraph-direction-right-to-left))
         (v18 (version<= (version-v18.0.0) ver)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-levels composed rtl ver) '(1 2))
           (equal (bidi-levels decomposed rtl ver)
                  (if v18 '(1 2 2) '(1 1 2)))
           (equal (bidi-display composed rtl ver) '(#x1B3B #x05D0))
           (equal (bidi-display decomposed rtl ver)
                  (if v18
                      '(#x1B3A #x1B35 #x05D0)
                    '(#x1B35 #x05D0 #x1B3A)))
           (equal (canonical-equivalent-p (bidi-display composed rtl ver)
                                          (bidi-display decomposed rtl ver)
                                          ver)
                  v18)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-balinese-canonical-equivalents-example
    (b* ((composed '(#x05D0 #x1B3B))
         (decomposed '(#x05D0 #x1B3A #x1B35))
         (rtl (paragraph-direction-right-to-left))
         (v18 (version<= (version-v18.0.0) ver)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-levels composed rtl ver) '(1 2))
           (equal (bidi-levels decomposed rtl ver)
                  (if v18 '(1 2 2) '(1 1 2)))
           (equal (bidi-display composed rtl ver) '(#x1B3B #x05D0))
           (equal (bidi-display decomposed rtl ver)
                  (if v18
                      '(#x1B3A #x1B35 #x05D0)
                    '(#x1B35 #x05D0 #x1B3A)))
           (equal (canonical-equivalent-p (bidi-display composed rtl ver)
                                          (bidi-display decomposed rtl ver)
                                          ver)
                  v18)))
    :rule-classes nil
    :use bidi-balinese-canonical-equivalents-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection bidi-hangul-canonical-equivalents-example
  :short "Two canonically equivalent texts
          that the algorithm does not display in equivalent ways,
          because rule L2 reverses the jamo of a Hangul syllable."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+AC00 HANGUL SYLLABLE GA is canonically equivalent to
     U+1100 HANGUL CHOSEONG KIYEOK followed by U+1161 HANGUL JUNGSEONG A.
     The texts are U+202E RIGHT-TO-LEFT OVERRIDE
     followed by one or the other,
     in a paragraph from left to right.
     After the override, the syllable and the two jamo get level 1,
     so rule L2 reverses the jamo;
     they are not combining marks (see @(tsee bidi-combining-mark-p)),
     so rule L3 does not put them back.
     The two displayed texts are not canonically equivalent.
     See @(see bidi-right-to-left-decomposition-exceptions)."))

  (defrulel bidi-hangul-canonical-equivalents-example-at-version-fix
    (b* ((ver (version-fix ver))
         (composed '(#x202E #xAC00))
         (decomposed '(#x202E #x1100 #x1161))
         (ltr (paragraph-direction-left-to-right)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-levels composed ltr ver) '(nil 1))
           (equal (bidi-levels decomposed ltr ver) '(nil 1 1))
           (equal (bidi-display composed ltr ver) '(#x202E #xAC00))
           (equal (bidi-display decomposed ltr ver) '(#x202E #x1161 #x1100))
           (not (canonical-equivalent-p (bidi-display composed ltr ver)
                                        (bidi-display decomposed ltr ver)
                                        ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule bidi-hangul-canonical-equivalents-example
    (b* ((composed '(#x202E #xAC00))
         (decomposed '(#x202E #x1100 #x1161))
         (ltr (paragraph-direction-left-to-right)))
      (and (canonical-equivalent-p composed decomposed ver)
           (equal (bidi-levels composed ltr ver) '(nil 1))
           (equal (bidi-levels decomposed ltr ver) '(nil 1 1))
           (equal (bidi-display composed ltr ver) '(#x202E #xAC00))
           (equal (bidi-display decomposed ltr ver) '(#x202E #x1161 #x1100))
           (not (canonical-equivalent-p (bidi-display composed ltr ver)
                                        (bidi-display decomposed ltr ver)
                                        ver))))
    :rule-classes nil
    :use bidi-hangul-canonical-equivalents-example-at-version-fix))
