; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "vertical-orientation-tables")
(include-book "general-category")

(include-book "data/v16.0.0/vertical-orientation")
(include-book "data/v17.0.0/vertical-orientation")
(include-book "data/v18.0.0/vertical-orientation")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ vertical-orientation-property
  :parents (unicode)
  :short "The @('Vertical_Orientation') property."
  :long
  (xdoc::topstring
   (xdoc::p
    "@('Vertical_Orientation') gives the default orientation
     of a character in a line of text that runs from top to bottom,
     as in Japanese or Chinese vertical text [UAX #50]:
     upright (@('U')), rotated (@('R')),
     or transformed, which means that the character
     needs a glyph of its own in vertical text,
     with a fallback to upright (@('Tu')) or to rotated (@('Tr')).
     See @(see vertical-orientation-tables) for the values.
     We take the property from the file @('VerticalOrientation.txt')
     of the Unicode Character Database, for each supported version.
     The code points that the file does not list are rotated;
     the file lists the unassigned code points that are upright.")
   (xdoc::p
    "The orientation applies to a grapheme cluster as a whole
     [UAX #50, Section 3.2.1]:
     see @(tsee vertical-orientation-of-cluster)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define vertical-orientation-runs ((ver versionp))
  :returns (runs vertical-orientation-run-listp)
  :short "The @('Vertical_Orientation') of every code point,
          as a list of runs, in a version of Unicode."
  (version-case ver
                :v16.0.0 *vertical-orientation-v16.0.0*
                :v17.0.0 *vertical-orientation-v17.0.0*
                :v18.0.0 *vertical-orientation-v18.0.0*)
  :hooks (:fix)
  ///
  (defrule vertical-orientation-runs-cover-all-code-points
    (vertical-orientation-run-list-covers-p
     0 #x10FFFF (vertical-orientation-runs ver))))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree vertical-orientation-tree
  :runs (vertical-orientation-runs ver)
  :runs-name vertical-orientation
  :enable (vertical-orientation-runs)
  :short "The search tree of the runs of @('Vertical_Orientation'),
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-vertical-orientation ((cp code-point-p) (ver versionp))
  :returns (value vertical-orientation-p)
  :short "The @('Vertical_Orientation') of a code point,
          in a version of Unicode."
  (mbe :logic (vertical-orientation-run-list-lookup
               cp (vertical-orientation-runs ver))
       :exec (vertical-orientation-range-tree-lookup
              cp (vertical-orientation-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define vertical-orientation-ranges ((value vertical-orientation-p)
                                     (ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points
          that have a given @('Vertical_Orientation'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in increasing order and do not overlap.
     They are computed from the list of runs at each call,
     by going through the whole list."))
  (vertical-orientation-run-list-ranges value
                                        (vertical-orientation-runs ver))
  :hooks (:fix)

  ///

  (defruled code-point-in-vertical-orientation-ranges
    (equal (code-point-in-ranges-p
            cp (vertical-orientation-ranges value ver))
           (equal (code-point-vertical-orientation cp ver)
                  (vertical-orientation-fix value)))
    :enable (code-point-vertical-orientation
             code-point-in-vertical-orientation-run-list-ranges))

  (defruled equal-of-code-point-vertical-orientation
    (equal (equal (code-point-vertical-orientation cp ver) value)
           (and (vertical-orientation-p value)
                (code-point-in-ranges-p
                 cp (vertical-orientation-ranges value ver))))
    :enable code-point-in-vertical-orientation-ranges
    :disable vertical-orientation-ranges))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define has-enclosing-mark-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has an enclosing mark,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, a code point whose @('General_Category')
     is @('Me') (@('Enclosing_Mark')),
     such as U+20DD COMBINING ENCLOSING CIRCLE."))
  (and (consp cps)
       (or (equal (code-point-general-category (car cps) ver)
                  (general-category-enclosing-mark))
           (has-enclosing-mark-p (cdr cps) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define vertical-orientation-of-cluster ((cps code-point-listp)
                                         (ver versionp))
  :guard (consp cps)
  :returns (value vertical-orientation-p)
  :short "The @('Vertical_Orientation') of a grapheme cluster,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The orientation is for a grapheme cluster as a whole:
     a combining mark is not turned apart from its base.
     It is the orientation of the first code point of the cluster,
     unless the cluster has an enclosing mark,
     and then the cluster is upright
     [UAX #50, Section 3.2.1].")
   (xdoc::p
    "The argument is the list of the code points of one cluster.
     [UAX #50] leaves the choice between
     the legacy and the extended grapheme clusters of [UAX #29]
     to the implementation
     (see @(see grapheme-clusters));
     this function does not check that its argument is a cluster of either
     kind, only that it is not empty."))
  (if (has-enclosing-mark-p cps ver)
      (vertical-orientation-upright)
    (code-point-vertical-orientation (car cps) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection vertical-orientation-examples
  :short "Examples of the @('Vertical_Orientation')
          of code points and of grapheme clusters."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0041 LATIN CAPITAL LETTER A, U+0020 SPACE
     and U+0628 ARABIC LETTER BEH are rotated;
     U+3042 HIRAGANA LETTER A, U+4E00, which is a CJK unified ideograph,
     U+AC00 HANGUL SYLLABLE GA, U+00A9 COPYRIGHT SIGN
     and U+1F600 GRINNING FACE are upright;
     U+3001 IDEOGRAPHIC COMMA and U+3041 HIRAGANA LETTER SMALL A
     are transformed, with a fallback to upright;
     U+300C LEFT CORNER BRACKET,
     U+30FC KATAKANA-HIRAGANA PROLONGED SOUND MARK
     and U+FF08 FULLWIDTH LEFT PARENTHESIS
     are transformed, with a fallback to rotated.
     Among the code points that no character is assigned to,
     U+0378 is rotated and U+2FE0 is upright;
     the private use code point U+E000 is upright.")
   (xdoc::p
    "The cluster of the letter A and U+0301 COMBINING ACUTE ACCENT
     is rotated, as the letter is;
     the cluster of the letter A and U+20DD COMBINING ENCLOSING CIRCLE
     is upright."))

  (defrulel vertical-orientation-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-vertical-orientation #x0041 ver)
                  (vertical-orientation-rotated))
           (equal (code-point-vertical-orientation #x0020 ver)
                  (vertical-orientation-rotated))
           (equal (code-point-vertical-orientation #x0628 ver)
                  (vertical-orientation-rotated))
           (equal (code-point-vertical-orientation #x3042 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #x4E00 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #xAC00 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #x00A9 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #x1F600 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #x3001 ver)
                  (vertical-orientation-transformed-upright))
           (equal (code-point-vertical-orientation #x3041 ver)
                  (vertical-orientation-transformed-upright))
           (equal (code-point-vertical-orientation #x300C ver)
                  (vertical-orientation-transformed-rotated))
           (equal (code-point-vertical-orientation #x30FC ver)
                  (vertical-orientation-transformed-rotated))
           (equal (code-point-vertical-orientation #xFF08 ver)
                  (vertical-orientation-transformed-rotated))
           (equal (code-point-vertical-orientation #x0378 ver)
                  (vertical-orientation-rotated))
           (equal (code-point-vertical-orientation #x2FE0 ver)
                  (vertical-orientation-upright))
           (equal (code-point-vertical-orientation #xE000 ver)
                  (vertical-orientation-upright))
           (equal (vertical-orientation-of-cluster '(#x0041 #x0301) ver)
                  (vertical-orientation-rotated))
           (equal (vertical-orientation-of-cluster '(#x0041 #x20DD) ver)
                  (vertical-orientation-upright))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule vertical-orientation-examples
    (and (equal (code-point-vertical-orientation #x0041 ver)
                (vertical-orientation-rotated))
         (equal (code-point-vertical-orientation #x0020 ver)
                (vertical-orientation-rotated))
         (equal (code-point-vertical-orientation #x0628 ver)
                (vertical-orientation-rotated))
         (equal (code-point-vertical-orientation #x3042 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #x4E00 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #xAC00 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #x00A9 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #x1F600 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #x3001 ver)
                (vertical-orientation-transformed-upright))
         (equal (code-point-vertical-orientation #x3041 ver)
                (vertical-orientation-transformed-upright))
         (equal (code-point-vertical-orientation #x300C ver)
                (vertical-orientation-transformed-rotated))
         (equal (code-point-vertical-orientation #x30FC ver)
                (vertical-orientation-transformed-rotated))
         (equal (code-point-vertical-orientation #xFF08 ver)
                (vertical-orientation-transformed-rotated))
         (equal (code-point-vertical-orientation #x0378 ver)
                (vertical-orientation-rotated))
         (equal (code-point-vertical-orientation #x2FE0 ver)
                (vertical-orientation-upright))
         (equal (code-point-vertical-orientation #xE000 ver)
                (vertical-orientation-upright))
         (equal (vertical-orientation-of-cluster '(#x0041 #x0301) ver)
                (vertical-orientation-rotated))
         (equal (vertical-orientation-of-cluster '(#x0041 #x20DD) ver)
                (vertical-orientation-upright)))
    :rule-classes nil
    :use vertical-orientation-examples-at-version-fix))
