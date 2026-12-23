; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-point-types")
(include-book "grapheme-extend")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ escaped-code-points
  :parents (unicode nonstandard-definitions)
  :short "The code points that a display for programmers
          writes as escapes."
  :long
  (xdoc::topstring
   (xdoc::p
    "A program that shows a string to a programmer,
     in a message or in a debugger,
     writes some characters by their code points, as escapes:
     the ones that would not be seen,
     such as a control or a space other than U+0020,
     and the ones that would attach to the character before them,
     such as a combining accent.
     The Unicode Standard does not say which characters those are.
     The test here is one that an implementation uses
     (see @(see unicode-coverage), under the programming languages);
     it is stated with two definitions of the standard,
     the basic types of code points
     [Unicode, Section 2.4, Table 2-3]
     (see @(see code-point-types))
     and the property @('Grapheme_Extend')
     (see @(see grapheme-extend)).")
   (xdoc::p
    "A code point is printable
     if it is U+0020 SPACE, or if it is a graphic code point
     whose @('General_Category') is not @('Zs') (@('Space_Separator')).
     So the printable code points are U+0020 and
     the letters, marks, numbers, punctuation and symbols.
     A code point is escaped if it is not printable
     or if it has @('Grapheme_Extend').
     Both depend on the version of Unicode:
     a code point that is not assigned is not printable.")
   (xdoc::p
    "An implementation may write some of the escaped code points
     in a shorter way, such as a backslash and a letter for a tab,
     and may also put a backslash before a printable one,
     such as a quotation mark; that is outside this test."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define printable-code-point-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is printable, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is U+0020, or a graphic code point
     (see @(tsee code-point-basic-type))
     that is not a space separator.
     See @(see escaped-code-points)."))
  (b* ((cp (code-point-fix cp)))
    (or (equal cp #x0020)
        (and (equal (basic-type-kind (code-point-basic-type cp ver))
                    :graphic)
             (not (equal (general-category-kind
                          (code-point-general-category cp ver))
                         :space-separator)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define escaped-code-point-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is escaped, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is not printable
     (see @(tsee printable-code-point-p))
     or has the property @('Grapheme_Extend')
     (see @(tsee grapheme-extend-p)).
     See @(see escaped-code-points)."))
  (or (not (printable-code-point-p cp ver))
      (grapheme-extend-p cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define escaped-code-point-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that are escaped,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are computed at each call
     from the ranges of the graphic code points,
     of the space separators and of @('Grapheme_Extend').
     They are in normal form (see @(tsee ranges-normalized-p)).
     The theorem says that these are the code points
     of @(tsee escaped-code-point-p)."))
  (ranges-union
   (ranges-complement
    (ranges-union
     (list (range #x0020 #x0020))
     (ranges-difference
      (basic-type-ranges (basic-type-graphic) ver)
      (general-category-ranges (general-category-space-separator) ver))))
   (grapheme-extend-ranges ver))
  :hooks (:fix)

  ///

  (defrule ranges-normalized-p-of-escaped-code-point-ranges
    (ranges-normalized-p (escaped-code-point-ranges ver)))

  (defruled code-point-in-escaped-code-point-ranges
    (equal (code-point-in-ranges-p cp (escaped-code-point-ranges ver))
           (escaped-code-point-p cp ver))
    :enable (escaped-code-point-p
             printable-code-point-p
             grapheme-extend-p
             code-point-in-ranges-p
             code-point-in-range-p
             code-point-in-basic-type-ranges
             code-point-in-general-category-ranges
             equal-of-basic-type-graphic
             equal-of-general-category-space-separator)
    :disable ((:e basic-type-graphic)
              (:e general-category-space-separator))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection escaped-code-points-theorems
  :short "Theorems about the code points that are escaped."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that, up to U+007F,
     the printable code points are U+0020 to U+007E:
     the rest of that range is the controls.
     The second says that no code point below U+0300
     has @('Grapheme_Extend');
     so up to U+02FF a code point is escaped
     exactly when it is not printable.
     Both hold in each supported version.")
   (xdoc::p
    "The third theorem has examples, in each supported version.
     These are escaped:
     U+0009, a control;
     U+00A0 NO-BREAK SPACE, a space separator;
     U+00AD SOFT HYPHEN, a format character;
     U+0301 COMBINING ACUTE ACCENT, a nonspacing mark;
     U+FF9E HALFWIDTH KATAKANA VOICED SOUND MARK,
     a letter that has @('Grapheme_Extend');
     U+E000, a private-use code point;
     U+0378, to which no character is assigned;
     and the noncharacter U+FFFF.
     These are not:
     U+0020; the letter U+00E9;
     U+0903 DEVANAGARI SIGN VISARGA, a spacing mark;
     and U+115F HANGUL CHOSEONG FILLER, a letter
     that has the property @('Default_Ignorable_Code_Point')."))

  (defrulel ascii-facts-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (ranges-intersection (escaped-code-point-ranges ver)
                                       (list (range #x0000 #x007F)))
                  (list (range #x0000 #x001F)
                        (range #x007F #x007F)))
           (equal (ranges-intersection (grapheme-extend-ranges ver)
                                       (list (range #x0000 #x02FF)))
                  nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule printable-code-point-p-when-below-80
    (implies (< (code-point-fix cp) #x80)
             (equal (printable-code-point-p cp ver)
                    (and (<= #x20 (code-point-fix cp))
                         (<= (code-point-fix cp) #x7E))))
    :use (ascii-facts-at-version-fix
          (:instance code-point-in-ranges-p-of-ranges-intersection
                     (ranges1 (escaped-code-point-ranges (version-fix ver)))
                     (ranges2 (list (range #x0000 #x007F))))
          (:instance code-point-in-ranges-p-of-ranges-intersection
                     (ranges1 (grapheme-extend-ranges (version-fix ver)))
                     (ranges2 (list (range #x0000 #x02FF)))))
    :enable (code-point-in-escaped-code-point-ranges
             escaped-code-point-p
             grapheme-extend-p
             code-point-in-ranges-p
             code-point-in-range-p)
    :disable code-point-in-ranges-p-of-ranges-intersection)

  (defrule not-grapheme-extend-p-when-below-300
    (implies (< (code-point-fix cp) #x300)
             (not (grapheme-extend-p cp ver)))
    :use (ascii-facts-at-version-fix
          (:instance code-point-in-ranges-p-of-ranges-intersection
                     (ranges1 (grapheme-extend-ranges (version-fix ver)))
                     (ranges2 (list (range #x0000 #x02FF)))))
    :enable (grapheme-extend-p
             code-point-in-ranges-p
             code-point-in-range-p)
    :disable code-point-in-ranges-p-of-ranges-intersection)

  (defrulel escaped-code-point-p-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (escaped-code-point-p #x0009 ver)
           (escaped-code-point-p #x00A0 ver)
           (escaped-code-point-p #x00AD ver)
           (escaped-code-point-p #x0301 ver)
           (escaped-code-point-p #xFF9E ver)
           (escaped-code-point-p #xE000 ver)
           (escaped-code-point-p #x0378 ver)
           (escaped-code-point-p #xFFFF ver)
           (not (escaped-code-point-p #x0020 ver))
           (not (escaped-code-point-p #x00E9 ver))
           (not (escaped-code-point-p #x0903 ver))
           (not (escaped-code-point-p #x115F ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule escaped-code-point-p-examples
    (and (escaped-code-point-p #x0009 ver)
         (escaped-code-point-p #x00A0 ver)
         (escaped-code-point-p #x00AD ver)
         (escaped-code-point-p #x0301 ver)
         (escaped-code-point-p #xFF9E ver)
         (escaped-code-point-p #xE000 ver)
         (escaped-code-point-p #x0378 ver)
         (escaped-code-point-p #xFFFF ver)
         (not (escaped-code-point-p #x0020 ver))
         (not (escaped-code-point-p #x00E9 ver))
         (not (escaped-code-point-p #x0903 ver))
         (not (escaped-code-point-p #x115F ver)))
    :rule-classes nil
    :use escaped-code-point-p-examples-at-version-fix))
