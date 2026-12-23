; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "east-asian-width")
(include-book "line-break-ambiguous")
(include-book "default-ignorable")
(include-book "grapheme-extend")
(include-book "hangul-syllable-type")
(include-book "prepended-concatenation-marks")
(include-book "decompositions")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display-width
  :parents (unicode nonstandard-definitions)
  :short "The width of a character in the columns of a display,
          as [unicode-width] computes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A terminal, and a program that aligns text in it,
     give each character a number of columns:
     most characters take one column,
     ideographs take two, and combining marks take none.
     Unicode does not define this number.
     [UAX #11] gives each character an @('East_Asian_Width')
     (see @(see east-asian-width-property)),
     which says how wide the character is in East Asian legacy sets,
     and recommends that the ambiguous characters,
     which are wide in some contexts and narrow in others,
     be treated as narrow when the context cannot be established.")
   (xdoc::p
    "The library "
    (xdoc::ahref "https://github.com/unicode-rs/unicode-width"
                 "@('unicode-width')")
    " [unicode-width]
     computes the width of a character from @('East_Asian_Width')
     and other properties, by rules that its documentation lists
     (in the section `Rules for determining width')
     in order of decreasing precedence,
     in two contexts: outside an East Asian context,
     where the ambiguous characters take one column,
     and in an East Asian context, where they take two.
     These are the rules for one character, with their numbers there:")
   (xdoc::ul
    (xdoc::li
     "A control character, that is,
      a character whose @('General_Category') is @('Cc'),
      has no width.")
    (xdoc::li
     "Rule 2.1: U+2D7F TIFINAGH CONSONANT JOINER takes one column,
      and so do, from Unicode 18.0.0 on,
      U+FF9E HALFWIDTH KATAKANA VOICED SOUND MARK
      and U+FF9F HALFWIDTH KATAKANA SEMI-VOICED SOUND MARK.")
    (xdoc::li
     "Rule 2.2: U+115F HANGUL CHOSEONG FILLER
      and U+17A4 KHMER INDEPENDENT VOWEL QAA take two columns.")
    (xdoc::li
     "Rule 2.3: U+17D8 KHMER SIGN BEYYAL takes three columns.")
    (xdoc::li
     "Rule 2.4: the characters of @(tsee display-width-zero-p)
      take no column.")
    (xdoc::li
     "Rule 2.5: the characters whose @('East_Asian_Width')
      is @('F') or @('W') take two columns.")
    (xdoc::li
     "Rule 2.6: the characters of @(tsee display-width-ambiguous-p)
      take two columns in an East Asian context and one otherwise.")
    (xdoc::li
     "Rule 2.7: every other character takes one column."))
   (xdoc::p
    "The function @(tsee code-point-display-width) is these rules,
     as the versions 0.2.1, 0.2.2 and 0.2.3 of the library,
     which are for Unicode 16.0.0, 17.0.0 and 18.0.0, list them.
     The rules of the three versions are the same,
     except that version 0.2.3 adds U+FF9E and U+FF9F to rule 2.1;
     in the three versions of Unicode,
     these two characters have @('Grapheme_Extend'),
     so in versions 0.2.1 and 0.2.2 rule 2.4 gives them no column.
     The widths of every code point,
     in both contexts and in each supported version,
     are those that the library gives in its version for that version.")
   (xdoc::p
    "The library also has rules for strings,
     where some sequences of characters take another number of columns
     than the sum of the widths of their characters,
     such as emoji sequences, some ligatures,
     and a carriage return followed by a line feed;
     a control character counts there as one column.
     Those rules are in @(see display-width-of-strings).")
   (xdoc::p
    "For the programs that use these widths,
     see @(see unicode-coverage)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define display-width-zero-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point takes no column [unicode-width, rule 2.4],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that have
     @('Default_Ignorable_Code_Point') (see @(see default-ignorable))
     or @('Grapheme_Extend') (see @(see grapheme-extend));
     the code points whose @('Hangul_Syllable_Type')
     is @('V') or @('T')
     (see @(see hangul-syllable-type-property)),
     that is, the conjoining jamo of the vowels
     and of the trailing consonants;
     five prepended concatenation marks:
     U+0605 ARABIC NUMBER MARK ABOVE,
     U+070F SYRIAC ABBREVIATION MARK,
     U+0890 ARABIC POUND MARK ABOVE,
     U+0891 ARABIC PIASTRE MARK ABOVE
     and U+08E2 ARABIC DISPUTED END OF AYAH;
     the code points whose @('Grapheme_Cluster_Break') is @('Prepend')
     and that do not have @('Prepended_Concatenation_Mark')
     (see @(see grapheme-cluster-break-property)
     and @(see prepended-concatenation-marks));
     and U+A8FA DEVANAGARI CARET.")
   (xdoc::p
    "U+115F has @('Default_Ignorable_Code_Point'),
     and U+2D7F, U+FF9E and U+FF9F have @('Grapheme_Extend'),
     but rules 2.2 and 2.1, which come first, give them a width,
     U+FF9E and U+FF9F from Unicode 18.0.0 on:
     see @(tsee code-point-display-width)."))
  (b* ((cp (code-point-fix cp)))
    (or (default-ignorable-p cp ver)
        (grapheme-extend-p cp ver)
        (b* ((hst (code-point-hangul-syllable-type cp ver)))
          (or (equal hst (hangul-syllable-type-v))
              (equal hst (hangul-syllable-type-t))))
        (and (member cp '(#x0605 #x070F #x0890 #x0891 #x08E2)) t)
        (and (equal (code-point-grapheme-cluster-break cp ver)
                    (grapheme-cluster-break-prepend))
             (not (prepended-concatenation-mark-p cp ver)))
        (equal cp #xA8FA)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define display-width-ambiguous-before-overlay-p ((cp code-point-p)
                                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is ambiguous by the first conditions
          of [unicode-width, rule 2.6], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that the code point is
     U+0387 GREEK ANO TELEIA,
     or that its @('East_Asian_Width') is @('A')
     or its @('Line_Break') is @('AI')
     (see @(see line-break-ambiguous))
     and its @('General_Category') is neither a letter
     nor @('Sk') (@('Modifier_Symbol')).
     The last condition of the rule,
     about the canonical decompositions that end with
     U+0338 COMBINING LONG SOLIDUS OVERLAY,
     is in @(tsee display-width-ambiguous-p).")
   (xdoc::p
    "The canonical decomposition of U+0387 is
     U+00B7 MIDDLE DOT, whose @('East_Asian_Width') is @('A')."))
  (b* ((cp (code-point-fix cp))
       (gc (code-point-general-category cp ver)))
    (or (equal cp #x0387)
        (and (or (equal (code-point-east-asian-width cp ver)
                        (east-asian-width-ambiguous))
                 (line-break-ambiguous-p cp ver))
             (not (general-category-letter-p gc))
             (not (equal gc (general-category-modifier-symbol))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define display-width-ambiguous-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point takes two columns in an East Asian context
          and one otherwise [unicode-width, rule 2.6],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, check that it is ambiguous
     by the first conditions of the rule
     (see @(tsee display-width-ambiguous-before-overlay-p)),
     or that its @('Decomposition_Mapping') is canonical
     and is a code point that is ambiguous by those conditions
     followed by U+0338 COMBINING LONG SOLIDUS OVERLAY,
     as is that of U+2262 NOT IDENTICAL TO,
     which is U+2261 IDENTICAL TO followed by U+0338.")
   (xdoc::p
    "These are not the code points
     whose @('East_Asian_Width') is @('A') (@('Ambiguous')):
     for example, the rule leaves out the letters.
     U+00E9 LATIN SMALL LETTER E WITH ACUTE has that value,
     and takes one column in both contexts
     (see @(see display-width-examples))."))
  (b* (((when (display-width-ambiguous-before-overlay-p cp ver)) t)
       ((mv canonical mapping) (decomposition-mapping cp ver)))
    (and canonical
         (equal (len mapping) 2)
         (equal (second mapping) #x0338)
         (display-width-ambiguous-before-overlay-p (first mapping) ver)))
  :guard-hints (("Goal" :in-theory (enable len)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-display-width ((cp code-point-p)
                                  (east-asian booleanp)
                                  (ver versionp))
  :returns (width acl2::maybe-natp)
  :short "The number of columns that a code point takes [unicode-width],
          in an East Asian context or not,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @('nil') for a control character.
     The rules are listed in @(see display-width).
     With @('east-asian') false,
     this is the function @('UnicodeWidthChar::width') of the library;
     with @('east-asian') true,
     it is @('UnicodeWidthChar::width_cjk')."))
  (b* ((cp (code-point-fix cp)))
    (cond ((equal (code-point-general-category cp ver)
                  (general-category-control))
           nil)
          ((or (equal cp #x2D7F)
               (and (version<= (version-v18.0.0) ver)
                    (or (equal cp #xFF9E) (equal cp #xFF9F))))
           1)
          ((or (equal cp #x115F) (equal cp #x17A4)) 2)
          ((equal cp #x17D8) 3)
          ((display-width-zero-p cp ver) 0)
          ((b* ((eaw (code-point-east-asian-width cp ver)))
             (or (equal eaw (east-asian-width-fullwidth))
                 (equal eaw (east-asian-width-wide))))
           2)
          ((display-width-ambiguous-p cp ver) (if east-asian 2 1))
          (t 1)))
  :hooks (:fix)

  ///

  (defrule code-point-display-width-upper-bound
    (implies (code-point-display-width cp east-asian ver)
             (<= (code-point-display-width cp east-asian ver) 3))
    :rule-classes :linear)

  (defruled code-point-display-width-when-control
    (iff (code-point-display-width cp east-asian ver)
         (not (equal (code-point-general-category cp ver)
                     (general-category-control)))))

  (defruled code-point-display-width-in-east-asian-context
    (implies (not (equal (code-point-display-width cp t ver)
                         (code-point-display-width cp nil ver)))
             (and (equal (code-point-display-width cp nil ver) 1)
                  (equal (code-point-display-width cp t ver) 2)
                  (display-width-ambiguous-p cp ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection display-width-examples
  :short "Examples of the widths of characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     U+0000 has no width;
     U+0041 LATIN CAPITAL LETTER A takes one column;
     U+0301 COMBINING ACUTE ACCENT takes none;
     U+4E00, an ideograph, takes two;
     U+00A1 INVERTED EXCLAMATION MARK, which is ambiguous,
     takes one column, or two in an East Asian context;
     U+201C LEFT DOUBLE QUOTATION MARK too;
     U+2262 NOT IDENTICAL TO too, by its decomposition;
     U+00E9 LATIN SMALL LETTER E WITH ACUTE, which is ambiguous
     but a letter, takes one column in both contexts;
     U+115F HANGUL CHOSEONG FILLER takes two columns;
     and U+17D8 KHMER SIGN BEYYAL takes three."))

  (defrulel display-width-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-display-width #x0000 nil ver) nil)
           (equal (code-point-display-width #x0041 nil ver) 1)
           (equal (code-point-display-width #x0301 nil ver) 0)
           (equal (code-point-display-width #x4E00 nil ver) 2)
           (equal (code-point-display-width #x00A1 nil ver) 1)
           (equal (code-point-display-width #x00A1 t ver) 2)
           (equal (code-point-display-width #x201C nil ver) 1)
           (equal (code-point-display-width #x201C t ver) 2)
           (equal (code-point-display-width #x2262 nil ver) 1)
           (equal (code-point-display-width #x2262 t ver) 2)
           (equal (code-point-east-asian-width #x00E9 ver)
                  (east-asian-width-ambiguous))
           (equal (code-point-display-width #x00E9 t ver) 1)
           (equal (code-point-display-width #x115F nil ver) 2)
           (equal (code-point-display-width #x17D8 t ver) 3)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule display-width-examples
    (and (equal (code-point-display-width #x0000 nil ver) nil)
         (equal (code-point-display-width #x0041 nil ver) 1)
         (equal (code-point-display-width #x0301 nil ver) 0)
         (equal (code-point-display-width #x4E00 nil ver) 2)
         (equal (code-point-display-width #x00A1 nil ver) 1)
         (equal (code-point-display-width #x00A1 t ver) 2)
         (equal (code-point-display-width #x201C nil ver) 1)
         (equal (code-point-display-width #x201C t ver) 2)
         (equal (code-point-display-width #x2262 nil ver) 1)
         (equal (code-point-display-width #x2262 t ver) 2)
         (equal (code-point-east-asian-width #x00E9 ver)
                (east-asian-width-ambiguous))
         (equal (code-point-display-width #x00E9 t ver) 1)
         (equal (code-point-display-width #x115F nil ver) 2)
         (equal (code-point-display-width #x17D8 t ver) 3))
    :rule-classes nil
    :use display-width-examples-at-version-fix))
