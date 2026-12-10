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
     [Stability, Property Value Stability] says of the property
     @('Bidi_Class') that its values preserve canonical equivalence.")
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
    "Rule L4 does not preserve canonical equivalence either,
     when it replaces a character by its @('Bidi_Mirroring_Glyph')
     as @(tsee bidi-display) does:
     see @(see bidi-mirroring-of-canonical-equivalents-example)."))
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
