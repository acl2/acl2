; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "display-width")
(include-book "joining-group-alef-lam")
(include-book "joining-type")
(include-book "combining-classes")
(include-book "emoji")
(include-book "variation-sequences")
(include-book "blocks")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(local
 (encapsulate ()
   (local (include-book "centaur/bitops/ihsext-basics" :dir :system))
   (defrule natp-of-logior-of-naturals
     (implies (and (natp x) (natp y))
              (natp (logior x y)))
     :rule-classes :type-prescription)
   (defrule natp-of-logand-of-natural
     (implies (natp x)
              (natp (logand x y)))
     :rule-classes :type-prescription)))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display-width-of-strings
  :parents (display-width)
  :short "The width of a string in the columns of a display,
          as [unicode-width] computes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The library [unicode-width] gives a string a number of columns
     that is not always the sum of the widths of its characters
     (see @(see display-width) for those).
     Its documentation lists the cases
     (in the section `Rules for determining width', under rule 1):")
   (xdoc::ul
    (xdoc::li
     "U+000D CARRIAGE RETURN followed by U+000A LINE FEED takes one column.
      A control character, which has no width by itself,
      counts as one column in a string.")
    (xdoc::li
     "A well-formed, fully-qualified emoji ZWJ sequence,
      an emoji modifier sequence and an emoji presentation sequence
      take two columns.")
    (xdoc::li
     "Outside an East Asian context, a text presentation sequence
      takes one column if its first character
      has @('Emoji_Presentation') and is not in the block
      Enclosed Ideographic Supplement.")
    (xdoc::li
     "The four quotation marks U+2018, U+2019, U+201C and U+201D
      take one column before U+FE00 VARIATION SELECTOR-1
      or U+FE02 VARIATION SELECTOR-3,
      and two before U+FE01 VARIATION SELECTOR-2.")
    (xdoc::li
     "A sequence that is canonically equivalent
      to one of U+16D68, U+16D69 and U+16D6A,
      three vowel signs of the Kirat Rai script, takes one column.")
    (xdoc::li
     "Ligatures of seven scripts take fewer columns than their characters:
      a letter whose @('Joining_Group') is @('Lam')
      followed by one where it is @('Alef'),
      with characters of no width whose @('Joining_Type')
      is @('Transparent') between them, takes one column;
      so do three sequences with U+200D ZERO WIDTH JOINER
      of the Buginese, Hebrew and Old Turkic scripts,
      a tone letter of the Lisu script from U+A4F8 to U+A4FB
      followed by U+A4FC or U+A4FD,
      and two consonants of the Tifinagh script
      with U+2D7F TIFINAGH CONSONANT JOINER or U+200D between them;
      and U+17D2 KHMER SIGN COENG followed by one of 30 letters
      of the Khmer script takes no column.
      A combining mark with @('Default_Ignorable_Code_Point')
      inside one of these sequences does not change its width,
      and neither does U+200D, except in the Arabic one.")
    (xdoc::li
     "In an East Asian context, U+003C, U+003D and U+003E
      take two columns before U+0338 COMBINING LONG SOLIDUS OVERLAY,
      also when characters that do not come between a base character
      and the overlay are between them."))
   (xdoc::p
    "The documentation does not say more precisely
     which sequences these are, for example what is
     a well-formed emoji ZWJ sequence.
     The library decides it with a state machine
     that reads the string from its last character to its first:
     for each character, a function gives the number of columns to add,
     which can be negative, and a new state,
     from the character and the state that the characters after it left.
     So the definitions here are that function and its states,
     as the source code of the library has them
     in its versions 0.2.1, 0.2.2 and 0.2.3,
     which are for Unicode 16.0.0, 17.0.0 and 18.0.0;
     and the sets of characters that the source code has as tables
     are defined here from the properties of Unicode
     that its documentation names.
     The states are numbers of 16 bits,
     and the function uses their bits:
     see @(see string-width-info).")
   (xdoc::p
    "The function is the same in the three versions,
     but for two things.
     In an East Asian context, version 0.2.1 treats only U+FE00
     as a variation selector of the quotation marks,
     and versions 0.2.2 and 0.2.3 also U+FE02.
     Outside an East Asian context,
     when the state has both the mark of a text presentation selector
     and that of a variation selector of the quotation marks,
     versions 0.2.1 and 0.2.2 do not look at the second mark,
     and version 0.2.3 does.
     @(tsee string-width-step) has both differences,
     by the version of Unicode.")
   (xdoc::p
    "The set of the characters that can stand between U+003C, U+003D
     or U+003E and U+0338 is, in the tables of the three versions,
     larger by seven code points
     than the rule of the documentation makes it:
     see @(tsee solidus-transparent-p), which is the rule.")
   (xdoc::p
    "For the programs that use these widths,
     see @(see unicode-coverage)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection string-width-info
  :short "The states of the computation of the width of a string
          [unicode-width]."
  :long
  (xdoc::topstring
   (xdoc::p
    "A state is a natural number below @($2^{16}$),
     which the source code of the library calls a @('WidthInfo').
     It says what the characters after the current one were,
     as far as that matters to the width.
     The constants are the states that the source code names,
     with its names.
     The state @('*width-info-default*') is that of the end of the string
     and of a character after which nothing special can happen.")
   (xdoc::p
    "Six bits have a meaning in several states:")
   (xdoc::ul
    (xdoc::li
     "@('#x8000'): U+FE0F VARIATION SELECTOR-16 came just after;")
    (xdoc::li
     "@('#x4000'): U+FE0E VARIATION SELECTOR-15 came just after;")
    (xdoc::li
     "@('#x0200'): a variation selector of the quotation marks
      came just after;")
    (xdoc::li
     "@('#x2000'): the state is kept when one of these three selectors
      comes before it, and the bit of the selector is added to it;
      a state without this bit is replaced by the state of the selector,
      except that the two states of U+200D before an emoji
      are kept before U+FE0F;")
    (xdoc::li
     "@('#x0800'): the state is kept
      when a combining mark that is default-ignorable comes before it;")
    (xdoc::li
     "@('#x0400'): U+200D ZERO WIDTH JOINER came just after,
      in a state with the bit @('#x0800')."))
   (xdoc::p
    "The functions on states below are those of the source code,
     which sets, clears and tests these bits."))

  (defconst *width-info-default* #x0000)
  (defconst *width-info-line-feed* #x0001)
  (defconst *width-info-emoji-modifier* #x0002)
  (defconst *width-info-regional-indicator* #x0003)
  (defconst *width-info-several-regional-indicator* #x0004)
  (defconst *width-info-emoji-presentation* #x0005)
  (defconst *width-info-zwj-emoji-presentation* #x1006)
  (defconst *width-info-vs16-zwj-emoji-presentation* #x9006)
  (defconst *width-info-keycap-zwj-emoji-presentation* #x1007)
  (defconst *width-info-vs16-keycap-zwj-emoji-presentation* #x9007)
  (defconst *width-info-regional-indicator-zwj-presentation* #x0009)
  (defconst *width-info-even-regional-indicator-zwj-presentation* #x000A)
  (defconst *width-info-odd-regional-indicator-zwj-presentation* #x000B)
  (defconst *width-info-tag-end-zwj-emoji-presentation* #x0010)
  (defconst *width-info-tag-d1-end-zwj-emoji-presentation* #x0011)
  (defconst *width-info-tag-d2-end-zwj-emoji-presentation* #x0012)
  (defconst *width-info-tag-d3-end-zwj-emoji-presentation* #x0013)
  (defconst *width-info-tag-a1-end-zwj-emoji-presentation* #x0019)
  (defconst *width-info-tag-a2-end-zwj-emoji-presentation* #x001A)
  (defconst *width-info-tag-a3-end-zwj-emoji-presentation* #x001B)
  (defconst *width-info-tag-a4-end-zwj-emoji-presentation* #x001C)
  (defconst *width-info-tag-a5-end-zwj-emoji-presentation* #x001D)
  (defconst *width-info-tag-a6-end-zwj-emoji-presentation* #x001E)
  (defconst *width-info-kirat-rai-vowel-sign-e* #x0020)
  (defconst *width-info-kirat-rai-vowel-sign-ai* #x0021)
  (defconst *width-info-variation-selector-1-2-or-3* #x0200)
  (defconst *width-info-variation-selector-15* #x4000)
  (defconst *width-info-variation-selector-16* #x8000)
  (defconst *width-info-joining-group-alef* #x30FF)
  (defconst *width-info-combining-long-solidus-overlay* #x3CFF)
  (defconst *width-info-solidus-overlay-alef* #x38FF)
  (defconst *width-info-hebrew-letter-lamed* #x3800)
  (defconst *width-info-zwj-hebrew-letter-lamed* #x3C00)
  (defconst *width-info-buginese-letter-ya* #x3801)
  (defconst *width-info-zwj-buginese-letter-ya* #x3C01)
  (defconst *width-info-buginese-vowel-sign-i-zwj-letter-ya* #x3C02)
  (defconst *width-info-tifinagh-consonant* #x3803)
  (defconst *width-info-zwj-tifinagh-consonant* #x3C03)
  (defconst *width-info-tifinagh-joiner-consonant* #x3C04)
  (defconst *width-info-lisu-tone-letter-mya-na-jeu* #x3C05)
  (defconst *width-info-old-turkic-letter-orkhon-i* #x3806)
  (defconst *width-info-zwj-old-turkic-letter-orkhon-i* #x3C06)
  (defconst *width-info-khmer-coeng-eligible-letter* #x3C07)

  (define width-info-emoji-presentation-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] has the bit of U+FE0F."
    (equal (logand (lnfix info) #x8000) #x8000)
    :hooks (:fix))

  (define width-info-zwj-emoji-presentation-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] is one of the two for U+FE0F
            before U+200D and an emoji."
    (equal (logand (lnfix info) #xB000) #x9000)
    :hooks (:fix))

  (define width-info-kept-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] has the bit @('#x2000'),
            so that it is kept before a variation selector."
    (equal (logand (lnfix info) #x2000) #x2000)
    :hooks (:fix))

  (define width-info-set-emoji-presentation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "The state [unicode-width] before U+FE0F,
            from the state after it."
    (b* ((info (lnfix info)))
      (if (or (width-info-kept-p info)
              (equal (logand info #x9000) #x1000))
          (logior info #x8000)
        *width-info-variation-selector-16*))
    :hooks (:fix))

  (define width-info-unset-emoji-presentation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "A state [unicode-width] without the bit of U+FE0F."
    (b* ((info (lnfix info)))
      (if (width-info-kept-p info)
          (logand info (lognot #x8000))
        *width-info-default*))
    :hooks (:fix))

  (define width-info-text-presentation-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] has the bit of U+FE0E."
    (equal (logand (lnfix info) #x4000) #x4000)
    :hooks (:fix))

  (define width-info-set-text-presentation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "The state [unicode-width] before U+FE0E,
            from the state after it."
    (b* ((info (lnfix info)))
      (if (width-info-kept-p info)
          (logior info #x4000)
        *width-info-variation-selector-15*))
    :hooks (:fix))

  (define width-info-unset-text-presentation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "A state [unicode-width] without the bit of U+FE0E."
    (logand (lnfix info) (lognot #x4000))
    :hooks (:fix))

  (define width-info-variation-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] has the bit
            of a variation selector of the quotation marks."
    (equal (logand (lnfix info) #x0200) #x0200)
    :hooks (:fix))

  (define width-info-set-variation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "The state [unicode-width] before a variation selector
            of the quotation marks, from the state after it."
    (b* ((info (lnfix info)))
      (if (width-info-kept-p info)
          (logior info #x0200)
        *width-info-variation-selector-1-2-or-3*))
    :hooks (:fix))

  (define width-info-unset-variation ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "A state [unicode-width] without the bit
            of a variation selector of the quotation marks."
    (logand (lnfix info) (lognot #x0200))
    :hooks (:fix))

  (define width-info-ligature-transparent-p ((info natp))
    :returns (yes/no booleanp)
    :short "Check if a state [unicode-width] has the bit @('#x0800'),
            so that it is kept before a default-ignorable combining mark."
    (equal (logand (lnfix info) #x0800) #x0800)
    :hooks (:fix))

  (define width-info-set-zwj ((info natp))
    :returns (new-info natp :rule-classes :type-prescription)
    :short "The state [unicode-width] before U+200D,
            from a state with the bit @('#x0800')."
    (logior (lnfix info) #x0400)
    :hooks (:fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-presentation-start-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point followed by U+FE0F
          is an emoji variation sequence,
          which takes two columns [unicode-width],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the first characters of the emoji presentation sequences
     that the file @('emoji-variation-sequences.txt') lists
     (see @(tsee emoji-variation-sequence-p))."))
  (emoji-variation-sequence-p (list (code-point-fix cp) #xFE0F) ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define text-presentation-start-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point followed by U+FE0E
          is a text presentation sequence
          that takes one column [unicode-width],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code point followed by U+FE0E is an emoji variation sequence
     (see @(tsee emoji-variation-sequence-p)),
     the code point has @('Emoji_Presentation'),
     and it is not in the block Enclosed Ideographic Supplement,
     whose characters stay wide in their text presentation."))
  (b* ((cp (code-point-fix cp)))
    (and (emoji-variation-sequence-p (list cp #xFE0E) ver)
         (emoji-presentation-p cp ver)
         (not (equal (code-point-block cp ver)
                     "Enclosed Ideographic Supplement"))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define ligature-transparent-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is U+200D ZERO WIDTH JOINER
          or a combining mark with @('Default_Ignorable_Code_Point'),
          which do not change the width of a ligature [unicode-width],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A combining mark is a code point whose @('General_Category')
     is @('Mn'), @('Mc') or @('Me').
     These code points can come inside a ligature
     without changing its width."))
  (b* ((cp (code-point-fix cp))
       (gc (code-point-general-category cp ver)))
    (or (equal cp #x200D)
        (and (default-ignorable-p cp ver)
             (general-category-case gc
                                    :nonspacing-mark t
                                    :spacing-mark t
                                    :enclosing-mark t
                                    :otherwise nil))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define transparent-zero-width-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point takes no column [unicode-width]
          and its @('Joining_Type') is @('Transparent'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These code points can come between the two letters
     of the Arabic ligature of lam and alef."))
  (and (equal (code-point-display-width cp nil ver) 0)
       (equal (code-point-joining-type cp ver)
              (joining-type-transparent)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define solidus-transparent-listp ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every code point of a list has a
          @('Canonical_Combining_Class') greater than 1
          or is one of @(tsee ligature-transparent-p) [unicode-width],
          in a version of Unicode."
  (or (endp cps)
      (and (or (< 1 (canonical-combining-class (car cps) ver))
               (ligature-transparent-p (car cps) ver))
           (solidus-transparent-listp (cdr cps) ver)))
  :hooks ((:fix :omit (cps))))

;;;;;;;;;;;;;;;;;;;;

(define solidus-transparent-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point can stand between a character
          and U+0338 COMBINING LONG SOLIDUS OVERLAY after it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "By the documentation of [unicode-width], these are the characters
     whose canonical decomposition has only characters
     whose @('Canonical_Combining_Class') is greater than 1
     or that are combining marks with @('Default_Ignorable_Code_Point').
     The @('Canonical_Combining_Class') of U+0338 is 1.
     The source code also lets U+200D pass,
     with the code points of @(tsee ligature-transparent-p).")
   (xdoc::p
    "The tables of the versions 0.2.1, 0.2.2 and 0.2.3 of the library
     have seven more code points, which this function does not have:
     U+1011B, U+1016B, U+102F5, U+109D4, U+10E74, U+1EC85 and U+1ED15.
     The rule does not hold of them, in any supported version
     (see @(see string-display-width-theorems)).
     On a string where one of them stands between
     U+003C, U+003D or U+003E and U+0338,
     in an East Asian context,
     the width of this library is one less than that of [unicode-width]."))
  (or (ligature-transparent-p cp ver)
      (solidus-transparent-listp (decomposition cp nil ver) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define khmer-coeng-eligible-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of the letters of the Khmer script
          that, after U+17D2 KHMER SIGN COENG, are written
          under the letter before, by [unicode-width]."
  (and (code-point-in-ranges-p cp
                               (list (range #x1780 #x1782)
                                     (range #x1784 #x1787)
                                     (range #x1789 #x178C)
                                     (range #x178E #x1793)
                                     (range #x1795 #x1798)
                                     (range #x179B #x179D)
                                     (range #x17A0 #x17A0)
                                     (range #x17A2 #x17A2)
                                     (range #x17A7 #x17A7)
                                     (range #x17AB #x17AC)
                                     (range #x17AF #x17AF)))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define tifinagh-consonant-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is a consonant of the Tifinagh script,
          by [unicode-width]: from U+2D31 to U+2D65, or U+2D6F."
  (b* ((cp (code-point-fix cp)))
    (or (and (<= #x2D31 cp) (<= cp #x2D65))
        (equal cp #x2D6F)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define quotation-variation-selector-p ((cp code-point-p)
                                        (east-asian booleanp)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is a variation selector
          that sets the width [unicode-width] of the four quotation marks
          U+2018, U+2019, U+201C and U+201D,
          in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Outside an East Asian context, where the quotation marks
     take one column, it is U+FE01 VARIATION SELECTOR-2,
     which makes them take two.
     In an East Asian context, where they take two columns,
     it is U+FE00 VARIATION SELECTOR-1, which makes them take one,
     and, from Unicode 17.0.0 on, also U+FE02 VARIATION SELECTOR-3."))
  (b* ((cp (code-point-fix cp)))
    (if east-asian
        (or (equal cp #xFE00)
            (and (equal cp #xFE02)
                 (version<= (version-v17.0.0) ver)))
      (equal cp #xFE01)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-width-info ((cp code-point-p)
                               (east-asian booleanp)
                               (ver versionp))
  :returns (info natp :rule-classes :type-prescription)
  :short "The state that a code point leaves for the code point before it
          when nothing special happens at it [unicode-width],
          in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Most code points leave the state @('*width-info-default*').
     The others are those that can end a sequence
     whose width is not the sum of the widths of its code points."))
  (b* ((cp (code-point-fix cp)))
    (cond ((equal cp #x000A) *width-info-line-feed*)
          ((emoji-modifier-p cp ver) *width-info-emoji-modifier*)
          ((regional-indicator-p cp ver) *width-info-regional-indicator*)
          ((emoji-presentation-p cp ver) *width-info-emoji-presentation*)
          ((equal cp #x16D67) *width-info-kirat-rai-vowel-sign-e*)
          ((equal cp #x16D68) *width-info-kirat-rai-vowel-sign-ai*)
          ((equal cp #xFE0F) *width-info-variation-selector-16*)
          ((and (not east-asian) (equal cp #xFE0E))
           *width-info-variation-selector-15*)
          ((quotation-variation-selector-p cp east-asian ver)
           *width-info-variation-selector-1-2-or-3*)
          ((and east-asian (equal cp #x0338))
           *width-info-combining-long-solidus-overlay*)
          ((joining-group-alef-p cp ver) *width-info-joining-group-alef*)
          ((equal cp #x05DC) *width-info-hebrew-letter-lamed*)
          ((equal cp #x1A10) *width-info-buginese-letter-ya*)
          ((tifinagh-consonant-p cp) *width-info-tifinagh-consonant*)
          ((equal cp #x10C03) *width-info-old-turkic-letter-orkhon-i*)
          ((or (equal cp #xA4FC) (equal cp #xA4FD))
           *width-info-lisu-tone-letter-mya-na-jeu*)
          ((khmer-coeng-eligible-p cp)
           *width-info-khmer-coeng-eligible-letter*)
          (t *width-info-default*)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define string-width-step ((cp code-point-p)
                           (next natp)
                           (east-asian booleanp)
                           (ver versionp))
  :returns (mv (delta integerp :rule-classes :type-prescription)
               (info natp :rule-classes :type-prescription))
  :short "The number of columns that a code point adds to the width
          of a string, and the state for the code point before it,
          from the state that the code points after it left
          [unicode-width], in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the function @('width_in_str') of the source code,
     and @('width_in_str_cjk') for an East Asian context.
     The steps are in the order of the source code:")
   (xdoc::ol
    (xdoc::li
     "After U+FE0F, the first character of an emoji presentation sequence
      takes two columns,
      or none if the sequence comes before U+200D and an emoji,
      whose two columns are those of the whole ZWJ sequence.
      Before another character, U+FE0F has no effect.")
    (xdoc::li
     "In an East Asian context, U+003C, U+003D and U+003E
      take two columns before U+0338.")
    (xdoc::li
     "A code point up to U+00A0 takes one column,
      but U+000D before U+000A takes none.")
    (xdoc::li
     "At the end of the string, or after a code point
      that left the default state,
      the code point takes its own width
      and leaves its own state (@(tsee code-point-width-info)).")
    (xdoc::li
     "A variation selector takes no column and adds its bit to the state,
      or replaces the state.")
    (xdoc::li
     "After U+FE0E, outside an East Asian context,
      a character of @(tsee text-presentation-start-p) takes one column.
      After a variation selector of the quotation marks,
      a quotation mark takes the other number of columns
      than it takes alone.")
    (xdoc::li
     "U+200D and the default-ignorable combining marks
      take no column and keep a state that has the bit @('#x0800').")
    (xdoc::li
     "The pairs of a state and a code point
      that continue or complete a sequence:
      the ligatures, the emoji modifier sequences,
      the pairs of regional indicators, the emoji ZWJ sequences
      with their keycap, flag and tag sequences,
      and the vowel signs of Kirat Rai.")
    (xdoc::li
     "Otherwise the code point takes its own width
      and leaves its own state."))
   (xdoc::p
    "The number of columns is negative in three cases,
     where a code point takes back a column
     that a code point after it added:
     U+17D2 before a letter of @(tsee khmer-coeng-eligible-p),
     the first consonant of a Tifinagh ligature with U+2D7F,
     and every second regional indicator of a run before U+200D."))
  (b* ((cp (code-point-fix cp))
       (next (lnfix next))
       (east-asian (acl2::bool-fix east-asian))
       (ver (version-fix ver))
       ;; 1. after U+FE0F
       ((when (and (width-info-emoji-presentation-p next)
                   (emoji-presentation-start-p cp ver)))
        (mv (if (width-info-zwj-emoji-presentation-p next) 0 2)
            *width-info-emoji-presentation*))
       (next (if (width-info-emoji-presentation-p next)
                 (width-info-unset-emoji-presentation next)
               next))
       ;; 2. before U+0338, in an East Asian context
       ((when (and east-asian
                   (or (equal next *width-info-combining-long-solidus-overlay*)
                       (equal next *width-info-solidus-overlay-alef*))
                   (or (equal cp #x3C) (equal cp #x3D) (equal cp #x3E))))
        (mv 2 *width-info-default*))
       ;; 3. up to U+00A0
       ((when (<= cp #xA0))
        (cond ((equal cp #x0A) (mv 1 *width-info-line-feed*))
              ((and (equal cp #x0D) (equal next *width-info-line-feed*))
               (mv 0 *width-info-default*))
              (t (mv 1 *width-info-default*))))
       (width (nfix (code-point-display-width cp east-asian ver)))
       (info (code-point-width-info cp east-asian ver))
       ;; 4. after the default state
       ((when (equal next *width-info-default*)) (mv width info))
       ;; 5. variation selectors
       ((when (equal cp #xFE0F))
        (mv 0 (width-info-set-emoji-presentation next)))
       ((when (quotation-variation-selector-p cp east-asian ver))
        (mv 0 (width-info-set-variation next)))
       ((when (and (not east-asian) (equal cp #xFE0E)))
        (mv 0 (width-info-set-text-presentation next)))
       ;; 6. after U+FE0E and after a selector of the quotation marks
       (text (and (not east-asian)
                  (width-info-text-presentation-p next)))
       ((when (and text (text-presentation-start-p cp ver)))
        (mv 1 *width-info-default*))
       (next (if text (width-info-unset-text-presentation next) next))
       (variation (and (width-info-variation-p next)
                       (or east-asian
                           (not text)
                           (version<= (version-v18.0.0) ver))))
       ((when (and variation
                   (or (equal cp #x2018) (equal cp #x2019)
                       (equal cp #x201C) (equal cp #x201D))))
        (mv (if east-asian 1 2) *width-info-default*))
       (next (if variation (width-info-unset-variation next) next))
       ;; 7. U+200D and the default-ignorable combining marks
       ((when (and (width-info-ligature-transparent-p next)
                   (equal cp #x200D)))
        (mv 0 (width-info-set-zwj next)))
       ((when (and (width-info-ligature-transparent-p next)
                   (ligature-transparent-p cp ver)))
        (mv 0 next))
       (regional (and (<= #x1F1E6 cp) (<= cp #x1F1FF)))
       (even-regional
        (equal next *width-info-even-regional-indicator-zwj-presentation*))
       (odd-regional
        (equal next *width-info-odd-regional-indicator-zwj-presentation*))
       (tag-letter (and (<= #xE0061 cp) (<= cp #xE007A)))
       (tag-digit (and (<= #xE0030 cp) (<= cp #xE0039))))
    ;; 8. the pairs of a state and a code point
    (cond
     ((and east-asian
           (equal next *width-info-combining-long-solidus-overlay*)
           (solidus-transparent-p cp ver))
      (mv width *width-info-combining-long-solidus-overlay*))
     ((and east-asian
           (equal next *width-info-joining-group-alef*)
           (equal cp #x0338))
      (mv 0 *width-info-solidus-overlay-alef*))
     ;; the Arabic ligature of lam and alef
     ((and (equal next *width-info-joining-group-alef*)
           (joining-group-lam-p cp ver))
      (mv 0 *width-info-default*))
     ((and east-asian
           (equal next *width-info-solidus-overlay-alef*)
           (joining-group-lam-p cp ver))
      (mv 0 *width-info-default*))
     ((and (equal next *width-info-joining-group-alef*)
           (transparent-zero-width-p cp ver))
      (mv 0 *width-info-joining-group-alef*))
     ;; the Hebrew ligature of alef, U+200D and lamed
     ((and (equal next *width-info-zwj-hebrew-letter-lamed*)
           (equal cp #x05D0))
      (mv 0 *width-info-default*))
     ;; the Khmer coeng signs
     ((and (equal next *width-info-khmer-coeng-eligible-letter*)
           (equal cp #x17D2))
      (mv -1 *width-info-default*))
     ;; the Buginese ligature of a, i, U+200D and ya
     ((and (equal next *width-info-zwj-buginese-letter-ya*)
           (equal cp #x1A17))
      (mv 0 *width-info-buginese-vowel-sign-i-zwj-letter-ya*))
     ((and (equal next *width-info-buginese-vowel-sign-i-zwj-letter-ya*)
           (equal cp #x1A15))
      (mv 0 *width-info-default*))
     ;; the Tifinagh ligatures of two consonants
     ((and (or (equal next *width-info-tifinagh-consonant*)
               (equal next *width-info-zwj-tifinagh-consonant*))
           (equal cp #x2D7F))
      (mv 1 *width-info-tifinagh-joiner-consonant*))
     ((and (equal next *width-info-zwj-tifinagh-consonant*)
           (tifinagh-consonant-p cp))
      (mv 0 *width-info-default*))
     ((and (equal next *width-info-tifinagh-joiner-consonant*)
           (tifinagh-consonant-p cp))
      (mv -1 *width-info-default*))
     ;; the Lisu tone letters
     ((and (equal next *width-info-lisu-tone-letter-mya-na-jeu*)
           (<= #xA4F8 cp) (<= cp #xA4FB))
      (mv 0 *width-info-default*))
     ;; the Old Turkic ligature
     ((and (equal next *width-info-zwj-old-turkic-letter-orkhon-i*)
           (equal cp #x10C32))
      (mv 0 *width-info-default*))
     ;; emoji modifier sequences
     ((and (equal next *width-info-emoji-modifier*)
           (emoji-modifier-base-p cp ver))
      (mv 0 *width-info-emoji-presentation*))
     ;; regional indicators
     ((and (or (equal next *width-info-regional-indicator*)
               (equal next *width-info-several-regional-indicator*))
           regional)
      (mv 1 *width-info-several-regional-indicator*))
     ;; emoji ZWJ sequences
     ((and (or (equal next *width-info-emoji-presentation*)
               (equal next *width-info-several-regional-indicator*)
               even-regional
               odd-regional
               (equal next *width-info-emoji-modifier*))
           (equal cp #x200D))
      (mv 0 *width-info-zwj-emoji-presentation*))
     ((and (equal next *width-info-zwj-emoji-presentation*)
           (equal cp #x20E3))
      (mv 0 *width-info-keycap-zwj-emoji-presentation*))
     ((and (equal next *width-info-vs16-zwj-emoji-presentation*)
           (emoji-presentation-start-p cp ver))
      (mv 0 *width-info-emoji-presentation*))
     ((and (equal next *width-info-zwj-emoji-presentation*)
           regional)
      (mv 1 *width-info-regional-indicator-zwj-presentation*))
     ((and (or (equal next *width-info-regional-indicator-zwj-presentation*)
               odd-regional)
           regional)
      (mv -1 *width-info-even-regional-indicator-zwj-presentation*))
     ((and even-regional
           regional)
      (mv 3 *width-info-odd-regional-indicator-zwj-presentation*))
     ((and (equal next *width-info-zwj-emoji-presentation*)
           (<= #x1F3FB cp) (<= cp #x1F3FF))
      (mv 0 *width-info-emoji-modifier*))
     ;; tag sequences, from their end
     ((and (equal next *width-info-zwj-emoji-presentation*)
           (equal cp #xE007F))
      (mv 0 *width-info-tag-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a1-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-a1-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a2-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-a2-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a3-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-a3-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a4-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-a4-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a5-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-a5-end-zwj-emoji-presentation*)
           tag-letter)
      (mv 0 *width-info-tag-a6-end-zwj-emoji-presentation*))
     ((and (or (equal next *width-info-tag-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a1-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a2-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a3-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a4-end-zwj-emoji-presentation*))
           tag-digit)
      (mv 0 *width-info-tag-d1-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-d1-end-zwj-emoji-presentation*)
           tag-digit)
      (mv 0 *width-info-tag-d2-end-zwj-emoji-presentation*))
     ((and (equal next *width-info-tag-d2-end-zwj-emoji-presentation*)
           tag-digit)
      (mv 0 *width-info-tag-d3-end-zwj-emoji-presentation*))
     ((and (or (equal next *width-info-tag-a3-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a4-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a5-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-a6-end-zwj-emoji-presentation*)
               (equal next *width-info-tag-d3-end-zwj-emoji-presentation*))
           (equal cp #x1F3F4))
      (mv 0 *width-info-emoji-presentation*))
     ((and (equal next *width-info-zwj-emoji-presentation*)
           (equal info *width-info-emoji-presentation*))
      (mv 0 *width-info-emoji-presentation*))
     ;; the vowel signs of Kirat Rai
     ((and (equal next *width-info-kirat-rai-vowel-sign-e*) (equal cp #x16D63))
      (mv 0 *width-info-default*))
     ((and (equal next *width-info-kirat-rai-vowel-sign-e*) (equal cp #x16D67))
      (mv 0 *width-info-kirat-rai-vowel-sign-ai*))
     ((and (equal next *width-info-kirat-rai-vowel-sign-e*) (equal cp #x16D68))
      (mv 1 *width-info-kirat-rai-vowel-sign-e*))
     ((and (equal next *width-info-kirat-rai-vowel-sign-e*) (equal cp #x16D69))
      (mv 0 *width-info-default*))
     ((and (equal next *width-info-kirat-rai-vowel-sign-ai*) (equal cp #x16D63))
      (mv 0 *width-info-default*))
     ;; 9. otherwise
     (t (mv width info))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define string-width-fold ((cps code-point-listp)
                           (east-asian booleanp)
                           (ver versionp))
  :returns (mv (sum integerp :rule-classes :type-prescription)
               (info natp :rule-classes :type-prescription))
  :short "The sum of the columns that the code points of a list add,
          and the state that they leave [unicode-width],
          in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points are taken from the last to the first:
     the state for a code point is the one that the code points
     after it left, and the state after the last code point
     is the default one."))
  (b* (((when (endp cps)) (mv 0 *width-info-default*))
       ((mv sum next) (string-width-fold (cdr cps) east-asian ver))
       ((mv delta info) (string-width-step (car cps) next east-asian ver)))
    (mv (+ sum delta) info))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define string-display-width ((cps code-point-listp)
                              (east-asian booleanp)
                              (ver versionp))
  :returns (width natp :rule-classes :type-prescription)
  :short "The number of columns that a list of code points takes
          [unicode-width], in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the method @('width') of the library on strings,
     and @('width_cjk') if @('east-asian') is not @('nil').
     The library adds the numbers of @(tsee string-width-step)
     in an unsigned number; we take the sum as a natural number."))
  (b* (((mv sum &) (string-width-fold cps east-asian ver)))
    (nfix sum))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-point-width-in-string ((cp code-point-p)
                                    (east-asian booleanp)
                                    (ver versionp))
  :returns (width natp :rule-classes :type-prescription)
  :short "The number of columns that a code point takes
          as a string of one code point [unicode-width],
          in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is one column for a code point up to U+00A0,
     also for a control character,
     and the width of the code point
     (see @(tsee code-point-display-width)) for the others."))
  (if (<= (code-point-fix cp) #xA0)
      1
    (nfix (code-point-display-width cp east-asian ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-widths-sum ((cps code-point-listp)
                               (east-asian booleanp)
                               (ver versionp))
  :returns (sum natp :rule-classes :type-prescription)
  :short "The sum of the numbers of columns that the code points of a list
          take as strings of one code point [unicode-width],
          in a context and in a version of Unicode."
  (if (endp cps)
      0
    (+ (code-point-width-in-string (car cps) east-asian ver)
       (code-point-widths-sum (cdr cps) east-asian ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define display-width-special-p ((cp code-point-p)
                                 (east-asian booleanp)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is U+000A, or is above U+00A0
          and does not leave the default state [unicode-width],
          in a context and in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that can end a sequence
     whose width is not the sum of the widths of its code points
     (see @(tsee code-point-width-info)).
     This notion is this library's own:
     it is here to say of which strings
     the width is the sum of the widths of the code points."))
  (b* ((cp (code-point-fix cp)))
    (or (equal cp #x0A)
        (and (< #xA0 cp)
             (not (equal (code-point-width-info cp east-asian ver)
                         *width-info-default*)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define has-display-width-special-p ((cps code-point-listp)
                                     (east-asian booleanp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has a code point
          of @(tsee display-width-special-p) [unicode-width],
          in a context and in a version of Unicode."
  (and (consp cps)
       (or (display-width-special-p (car cps) east-asian ver)
           (has-display-width-special-p (cdr cps) east-asian ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection string-display-width-theorems
  :short "Theorems about the widths of strings, and examples."
  :long
  (xdoc::topstring
   (xdoc::p
    "The width of a string of one code point
     is that of @(tsee code-point-width-in-string).
     The width of a string without the code points
     of @(tsee display-width-special-p)
     is the sum of the widths of its code points:
     this is rule 2 of the documentation of [unicode-width]
     for those strings.
     An emoji presentation sequence
     that the file @('emoji-variation-sequences.txt') lists
     takes two columns.")
   (xdoc::p
    "The examples have a string for each case of rule 1
     of the documentation, with its width outside an East Asian context
     and in one; they are proved in every supported version.
     On the last string, the tables of the library give 3
     in an East Asian context: see @(tsee solidus-transparent-p),
     which does not hold of seven code points
     that those tables have."))

  (defrule string-display-width-of-one-code-point
    (equal (string-display-width (list cp) east-asian ver)
           (code-point-width-in-string cp east-asian ver))
    :enable (string-display-width
             string-width-fold
             string-width-step
             code-point-width-in-string
             nfix
             fix))

  (defrulel string-width-step-when-not-special
    (implies (not (display-width-special-p cp east-asian ver))
             (equal (string-width-step cp *width-info-default* east-asian ver)
                    (mv (code-point-width-in-string cp east-asian ver)
                        *width-info-default*)))
    :enable (string-width-step
             display-width-special-p
             code-point-width-in-string
             nfix
             fix))

  (defrulel string-width-fold-when-not-has-display-width-special-p
    (implies (not (has-display-width-special-p cps east-asian ver))
             (equal (string-width-fold cps east-asian ver)
                    (mv (code-point-widths-sum cps east-asian ver)
                        *width-info-default*)))
    :induct (code-point-widths-sum cps east-asian ver)
    :enable (string-width-fold
             code-point-widths-sum
             has-display-width-special-p))

  (defrule string-display-width-when-not-has-display-width-special-p
    (implies (not (has-display-width-special-p cps east-asian ver))
             (equal (string-display-width cps east-asian ver)
                    (code-point-widths-sum cps east-asian ver)))
    :enable (string-display-width
             nfix))

  (defrulel selector-16-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (code-point-display-width #xFE0F nil ver) 0)
           (equal (code-point-display-width #xFE0F t ver) 0)
           (equal (code-point-width-info #xFE0F nil ver)
                  *width-info-variation-selector-16*)
           (equal (code-point-width-info #xFE0F t ver)
                  *width-info-variation-selector-16*)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule string-display-width-of-emoji-presentation-sequence
    (implies (and (emoji-presentation-start-p cp ver)
                  (booleanp east-asian))
             (equal (string-display-width (list cp #xFE0F) east-asian ver)
                    2))
    :enable (string-display-width
             string-width-fold
             string-width-step
             nfix
             fix)
    :cases (east-asian)
    :use selector-16-at-version-fix)

  (defrulel not-solidus-transparent-p-of-seven-code-points-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (not (solidus-transparent-p #x1011B ver))
           (not (solidus-transparent-p #x1016B ver))
           (not (solidus-transparent-p #x102F5 ver))
           (not (solidus-transparent-p #x109D4 ver))
           (not (solidus-transparent-p #x10E74 ver))
           (not (solidus-transparent-p #x1EC85 ver))
           (not (solidus-transparent-p #x1ED15 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule not-solidus-transparent-p-of-seven-code-points
    (and (not (solidus-transparent-p #x1011B ver))
         (not (solidus-transparent-p #x1016B ver))
         (not (solidus-transparent-p #x102F5 ver))
         (not (solidus-transparent-p #x109D4 ver))
         (not (solidus-transparent-p #x10E74 ver))
         (not (solidus-transparent-p #x1EC85 ver))
         (not (solidus-transparent-p #x1ED15 ver)))
    :use not-solidus-transparent-p-of-seven-code-points-at-version-fix)

  (defrulel string-display-width-examples-at-version-fix
    (b* ((ver (version-fix ver))
         ;; U+000D, U+000A
         (cr-lf (list #x000D #x000A))
         ;; an emoji presentation sequence
         (heart (list #x2764 #xFE0F))
         ;; a text presentation sequence
         (watch (list #x231A #xFE0E))
         ;; an emoji modifier sequence
         (thumb (list #x1F44D #x1F3FB))
         ;; two regional indicators
         (flag (list #x1F1E6 #x1F1FF))
         ;; three regional indicators
         (indicators (list #x1F1E6 #x1F1E6 #x1F1E6))
         ;; a keycap sequence
         (keycap (list #x0023 #xFE0F #x20E3))
         ;; an emoji ZWJ sequence
         (family (list #x1F468 #x200D #x1F469 #x200D #x1F9D1))
         ;; the tag sequence of the flag of England
         (england (list #x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067
                        #xE007F))
         ;; U+2018, U+FE00
         (quote-vs1 (list #x2018 #xFE00))
         ;; U+201C, U+FE01
         (quote-vs2 (list #x201C #xFE01))
         ;; U+2019, U+FE02
         (quote-vs3 (list #x2019 #xFE02))
         ;; U+16D63, U+16D67, U+16D67: canonically equivalent to U+16D6A
         (kirat-rai (list #x16D63 #x16D67 #x16D67))
         ;; Arabic lam, shadda, alef
         (lam-alef (list #x0644 #x0651 #x0627))
         ;; a Khmer letter, U+17D2, a Khmer letter
         (coeng (list #x1780 #x17D2 #x1780))
         ;; a Tifinagh consonant, U+2D7F, a Tifinagh consonant
         (tifinagh (list #x2D31 #x2D7F #x2D32))
         ;; U+003C, U+0338
         (not-less (list #x003C #x0338))
         ;; U+003D, U+0301, U+0338
         (not-equal (list #x003D #x0301 #x0338))
         ;; U+003C, U+1011B, U+0338
         (aegean (list #x003C #x1011B #x0338)))
      (and (equal (string-display-width cr-lf nil ver) 1)
           (equal (string-display-width cr-lf t ver) 1)
           (equal (string-display-width heart nil ver) 2)
           (equal (string-display-width heart t ver) 2)
           (equal (string-display-width watch nil ver) 1)
           (equal (string-display-width watch t ver) 2)
           (equal (string-display-width thumb nil ver) 2)
           (equal (string-display-width thumb t ver) 2)
           (equal (string-display-width flag nil ver) 2)
           (equal (string-display-width flag t ver) 2)
           (equal (string-display-width indicators nil ver) 3)
           (equal (string-display-width indicators t ver) 3)
           (equal (string-display-width keycap nil ver) 2)
           (equal (string-display-width keycap t ver) 2)
           (equal (string-display-width family nil ver) 2)
           (equal (string-display-width family t ver) 2)
           (equal (string-display-width england nil ver) 2)
           (equal (string-display-width england t ver) 2)
           (equal (string-display-width quote-vs1 nil ver) 1)
           (equal (string-display-width quote-vs1 t ver) 1)
           (equal (string-display-width quote-vs2 nil ver) 2)
           (equal (string-display-width quote-vs2 t ver) 2)
           (equal (string-display-width quote-vs3 nil ver) 1)
           (equal (string-display-width quote-vs3 t ver)
                  (if (version<= (version-v17.0.0) ver) 1 2))
           (equal (string-display-width kirat-rai nil ver) 1)
           (equal (string-display-width kirat-rai t ver) 1)
           (equal (string-display-width lam-alef nil ver) 1)
           (equal (string-display-width lam-alef t ver) 1)
           (equal (string-display-width coeng nil ver) 1)
           (equal (string-display-width coeng t ver) 1)
           (equal (string-display-width tifinagh nil ver) 1)
           (equal (string-display-width tifinagh t ver) 1)
           (equal (string-display-width not-less nil ver) 1)
           (equal (string-display-width not-less t ver) 2)
           (equal (string-display-width not-equal nil ver) 1)
           (equal (string-display-width not-equal t ver) 2)
           (equal (string-display-width aegean nil ver) 2)
           (equal (string-display-width aegean t ver) 2)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule string-display-width-examples
    (b* (;; U+000D, U+000A
         (cr-lf (list #x000D #x000A))
         ;; an emoji presentation sequence
         (heart (list #x2764 #xFE0F))
         ;; a text presentation sequence
         (watch (list #x231A #xFE0E))
         ;; an emoji modifier sequence
         (thumb (list #x1F44D #x1F3FB))
         ;; two regional indicators
         (flag (list #x1F1E6 #x1F1FF))
         ;; three regional indicators
         (indicators (list #x1F1E6 #x1F1E6 #x1F1E6))
         ;; a keycap sequence
         (keycap (list #x0023 #xFE0F #x20E3))
         ;; an emoji ZWJ sequence
         (family (list #x1F468 #x200D #x1F469 #x200D #x1F9D1))
         ;; the tag sequence of the flag of England
         (england (list #x1F3F4 #xE0067 #xE0062 #xE0065 #xE006E #xE0067
                        #xE007F))
         ;; U+2018, U+FE00
         (quote-vs1 (list #x2018 #xFE00))
         ;; U+201C, U+FE01
         (quote-vs2 (list #x201C #xFE01))
         ;; U+2019, U+FE02
         (quote-vs3 (list #x2019 #xFE02))
         ;; U+16D63, U+16D67, U+16D67: canonically equivalent to U+16D6A
         (kirat-rai (list #x16D63 #x16D67 #x16D67))
         ;; Arabic lam, shadda, alef
         (lam-alef (list #x0644 #x0651 #x0627))
         ;; a Khmer letter, U+17D2, a Khmer letter
         (coeng (list #x1780 #x17D2 #x1780))
         ;; a Tifinagh consonant, U+2D7F, a Tifinagh consonant
         (tifinagh (list #x2D31 #x2D7F #x2D32))
         ;; U+003C, U+0338
         (not-less (list #x003C #x0338))
         ;; U+003D, U+0301, U+0338
         (not-equal (list #x003D #x0301 #x0338))
         ;; U+003C, U+1011B, U+0338
         (aegean (list #x003C #x1011B #x0338)))
      (and (equal (string-display-width cr-lf nil ver) 1)
           (equal (string-display-width cr-lf t ver) 1)
           (equal (string-display-width heart nil ver) 2)
           (equal (string-display-width heart t ver) 2)
           (equal (string-display-width watch nil ver) 1)
           (equal (string-display-width watch t ver) 2)
           (equal (string-display-width thumb nil ver) 2)
           (equal (string-display-width thumb t ver) 2)
           (equal (string-display-width flag nil ver) 2)
           (equal (string-display-width flag t ver) 2)
           (equal (string-display-width indicators nil ver) 3)
           (equal (string-display-width indicators t ver) 3)
           (equal (string-display-width keycap nil ver) 2)
           (equal (string-display-width keycap t ver) 2)
           (equal (string-display-width family nil ver) 2)
           (equal (string-display-width family t ver) 2)
           (equal (string-display-width england nil ver) 2)
           (equal (string-display-width england t ver) 2)
           (equal (string-display-width quote-vs1 nil ver) 1)
           (equal (string-display-width quote-vs1 t ver) 1)
           (equal (string-display-width quote-vs2 nil ver) 2)
           (equal (string-display-width quote-vs2 t ver) 2)
           (equal (string-display-width quote-vs3 nil ver) 1)
           (equal (string-display-width quote-vs3 t ver)
                  (if (version<= (version-v17.0.0) ver) 1 2))
           (equal (string-display-width kirat-rai nil ver) 1)
           (equal (string-display-width kirat-rai t ver) 1)
           (equal (string-display-width lam-alef nil ver) 1)
           (equal (string-display-width lam-alef t ver) 1)
           (equal (string-display-width coeng nil ver) 1)
           (equal (string-display-width coeng t ver) 1)
           (equal (string-display-width tifinagh nil ver) 1)
           (equal (string-display-width tifinagh t ver) 1)
           (equal (string-display-width not-less nil ver) 1)
           (equal (string-display-width not-less t ver) 2)
           (equal (string-display-width not-equal nil ver) 1)
           (equal (string-display-width not-equal t ver) 2)
           (equal (string-display-width aegean nil ver) 2)
           (equal (string-display-width aegean t ver) 2)))
    :use string-display-width-examples-at-version-fix))
