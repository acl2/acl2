; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "tailored-case-conversions")
(include-book "case-folding")
(include-book "simple-loose-matches")
(include-book "decompositions")
(include-book "normalization")
(include-book "combining-classes")
(include-book "scripts")
(include-book "general-category")
(include-book "case-ignorable")
(include-book "cased")

(include-book "std/util/defconsts" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ icu-case-conversions
  :parents (unicode unspecified-behavior)
  :short "The case conversions of [ICU4X]
          that the Unicode Standard does not define:
          the uppercase for Greek, the titlecase of the Dutch IJ,
          the Armenian ligature, the titlecase of a segment
          with its options, and the case closure."
  :long
  (xdoc::topstring
   (xdoc::p
    "The component for case mapping of [ICU4X]
     has the default case conversions of [Unicode, Section 3.13],
     those tailored for Lithuanian, Turkish and Azerbaijani,
     the case foldings and the simple case mappings:
     these are in @(see case-conversions),
     @(see tailored-case-conversions), @(see case-folding),
     @(see turkic-case-folding) and @(see case-mappings).
     It also has these operations,
     which the Unicode Standard does not define
     (see @(see unspecified-behavior)).
     The first three are tailorings for a language:
     the standard lets the case conversions be tailored
     and does not give these tailorings [Unicode, Section 3.13].")
   (xdoc::ul
    (xdoc::li
     "For Greek, the conversion to uppercase removes the accents
      and the other diacritics of the Greek letters,
      and keeps or adds a dialytika on an iota or an upsilon
      where the accent of the vowel before it is removed:
      see @(tsee to-uppercase-greek).")
    (xdoc::li
     "For Dutch, the conversion to titlecase of a segment
      that starts with the letters I and J, in either case,
      makes both uppercase:
      see @(tsee dutch-ij-length).")
    (xdoc::li
     "For Armenian, U+0587 ARMENIAN SMALL LIGATURE ECH YIWN
      has an uppercase and a titlecase of its own:
      see @(tsee to-uppercase-armenian)
      and @(tsee icu-titlecase-mapping).")
    (xdoc::li
     "The conversion to titlecase is of one segment of text,
      which the caller has found,
      with two options:
      where the segment is taken to start,
      and whether the rest is made lowercase or left as it is:
      see @(tsee icu-titlecase-segment).")
    (xdoc::li
     "The case closure of a code point and of a string:
      see @(tsee icu-case-closure-code-points),
      @(tsee icu-case-closure-string)
      and @(tsee icu-string-case-closure)."))
   (xdoc::p
    "The conversions to uppercase and to lowercase for a language
     are @(tsee icu-to-uppercase) and @(tsee icu-to-lowercase).")
   (xdoc::p
    "In Turkish and Azerbaijani, the titlecase of a segment
     differs from the conversion to titlecase
     of [Unicode, Section 3.13.2]
     when the segment starts with U+0049 LATIN CAPITAL LETTER I
     and U+0307 COMBINING DOT ABOVE,
     which together are canonically equivalent to
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE.
     The rule of [Unicode] maps each character of a word
     after the first cased one to its lowercase mapping,
     and in these languages the lowercase mapping of U+0307
     after a capital I is empty:
     the dot is removed, and the word starts with
     the capital I without a dot,
     while the same word written with U+0130 keeps its first letter.
     [ICU4X] keeps the dot after a capital I that starts the segment
     (see @(tsee icu-title-lowercase-mapping)).
     The theorem @('turkish-titlecase-canonical-equivalence-examples')
     in @(see icu-case-conversion-examples)
     shows both on the Turkish name of Istanbul.
     For the implementations that follow each,
     see @(see unicode-coverage).")
   (xdoc::p
    "The rules are those of the versions 2.3.0 and 2.4.0 of [ICU4X],
     whose data are for Unicode 17.0.0 and 18.0.0.
     The documentation of [ICU4X] describes the operations
     and gives examples;
     the rules for Greek, Dutch and Armenian,
     and for the Turkish titlecase,
     are those of its source code.
     For Unicode 16.0.0 the functions apply the same rules
     to the properties of that version.
     See @(see icu-case-conversion-examples)
     and @(see icu-case-conversion-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum icu-case-language
  :short "Fixtype of the languages
          for which [ICU4X] has case conversions of their own,
          and of all the others."
  :long
  (xdoc::topstring
   (xdoc::p
    "The values are:")
   (xdoc::ul
    (xdoc::li "@(':root'), for the languages without rules of their own.")
    (xdoc::li "@(':special-casing'), with a language
               for which @('SpecialCasing.txt') has case mappings
               (see @(tsee casing-language)):
               Lithuanian, Turkish or Azerbaijani.")
    (xdoc::li "@(':greek').")
    (xdoc::li "@(':dutch').")
    (xdoc::li "@(':armenian')."))
   (xdoc::p
    "[ICU4X] takes a language identifier
     and looks only at its language."))
  (:root ())
  (:special-casing ((language casing-language-p)))
  (:greek ())
  (:dutch ())
  (:armenian ())
  :pred icu-case-language-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define greek-accent-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of the accents
          that the Greek uppercase of [ICU4X] removes."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are U+0300 COMBINING GRAVE ACCENT (varia),
     U+0301 COMBINING ACUTE ACCENT (tonos, oxia),
     U+0342 COMBINING GREEK PERISPOMENI,
     and three marks that can look like the perispomeni:
     U+0302 COMBINING CIRCUMFLEX ACCENT, U+0303 COMBINING TILDE
     and U+0311 COMBINING INVERTED BREVE."))
  (and (member (code-point-fix cp)
               '(#x0300 #x0301 #x0342 #x0302 #x0303 #x0311))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-breathing-or-length-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of the breathings and length marks
          that the Greek uppercase of [ICU4X] removes."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are U+0304 COMBINING MACRON, U+0306 COMBINING BREVE,
     U+0313 COMBINING COMMA ABOVE (smooth breathing),
     U+0314 COMBINING REVERSED COMMA ABOVE (rough breathing)
     and U+0343 COMBINING GREEK KORONIS."))
  (and (member (code-point-fix cp)
               '(#x0304 #x0306 #x0313 #x0314 #x0343))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-diacritic-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is a diacritic
          that the Greek uppercase of [ICU4X] removes after a Greek letter."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the accents, the breathings and length marks,
     U+0308 COMBINING DIAERESIS (dialytika)
     and U+0344 COMBINING GREEK DIALYTIKA TONOS.
     U+0345 COMBINING GREEK YPOGEGRAMMENI is not one of them:
     it has an uppercase mapping."))
  (or (greek-accent-p cp)
      (greek-breathing-or-length-p cp)
      (and (member (code-point-fix cp) '(#x0308 #x0344)) t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum greek-letter-class
  :short "Fixtype of what the Greek uppercase of [ICU4X]
          knows of a code point: a Greek vowel with what it has,
          another Greek letter, or neither."
  :long
  (xdoc::topstring
   (xdoc::p
    "A vowel has its base, which is the uppercase letter without diacritics,
     and three flags: whether the code point has an accent,
     a dialytika, and a ypogegrammeni, in its canonical decomposition.
     For another letter, there is one flag,
     which says whether it is a rho."))
  (:none ())
  (:vowel ((base code-point-p)
           (accented booleanp)
           (dialytika booleanp)
           (ypogegrammeni booleanp)))
  (:consonant ((rho booleanp)))
  :pred greek-letter-class-p)

;;;;;;;;;;;;;;;;;;;;

(define greek-letter-class-step ((cp code-point-p)
                                 (class greek-letter-class-p)
                                 (ver versionp))
  :returns (new-class greek-letter-class-p)
  :short "What a code point of a canonical decomposition
          adds to the class of a Greek letter [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "An accent, U+0308 or U+0345 sets its flag, if the class is a vowel.
     A breathing or a length mark changes nothing,
     and neither does a code point from U+1D00 to U+1DBF, or U+AB65.
     Any other letter starts a class:
     a vowel if its uppercase mapping is one of the eight letters
     U+0391, U+0395, U+0397, U+0399, U+039F, U+03A5, U+03A9 and U+03D2,
     and otherwise a consonant, which is a rho
     if its uppercase mapping is U+03A1."))
  (b* ((cp (code-point-fix cp))
       (class (greek-letter-class-fix class)))
    (cond ((greek-accent-p cp)
           (greek-letter-class-case
            class
            :vowel (change-greek-letter-class-vowel class :accented t)
            :otherwise class))
          ((equal cp #x0308)
           (greek-letter-class-case
            class
            :vowel (change-greek-letter-class-vowel class :dialytika t)
            :otherwise class))
          ((equal cp #x0345)
           (greek-letter-class-case
            class
            :vowel (change-greek-letter-class-vowel class :ypogegrammeni t)
            :otherwise class))
          ((greek-breathing-or-length-p cp) class)
          ((or (and (<= #x1D00 cp) (<= cp #x1DBF))
               (equal cp #xAB65))
           class)
          ((general-category-letter-p (code-point-general-category cp ver))
           (b* ((upper (uppercase-mapping cp ver))
                ((unless (and (consp upper) (endp (cdr upper)))) class)
                (upper (code-point-fix (car upper))))
             (if (member upper '(#x0391 #x0395 #x0397 #x0399
                                 #x039F #x03A5 #x03A9 #x03D2))
                 (greek-letter-class-vowel upper nil nil nil)
               (greek-letter-class-consonant (equal upper #x03A1)))))
          (t class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-letter-class-of-reversed ((cps code-point-listp)
                                        (ver versionp))
  :returns (class greek-letter-class-p)
  :short "The class that the code points of a list give,
          taken from the last to the first [ICU4X],
          in a version of Unicode."
  (if (endp cps)
      (greek-letter-class-none)
    (greek-letter-class-step (car cps)
                             (greek-letter-class-of-reversed (cdr cps) ver)
                             ver))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-point-greek-letter-class ((cp code-point-p)
                                       (ver versionp))
  :returns (class greek-letter-class-p)
  :short "What the Greek uppercase of [ICU4X] knows of a code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point has a class other than @(':none')
     only if its @('Script') is @('Greek')
     and its @('General_Category') is one of the letters.
     Then its class is what the code points of its
     canonical decomposition give, from the first to the last:
     see @(tsee greek-letter-class-step).
     [ICU4X] has a table of the classes,
     which a program of its tests derives in this way."))
  (if (and (equal (code-point-script cp ver) (script-greek))
           (general-category-letter-p (code-point-general-category cp ver)))
      (greek-letter-class-of-reversed (rev (decomposition cp nil ver)) ver)
    (greek-letter-class-none))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define has-greek-accent-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has an accent
          of the Greek uppercase of [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, an accent of @(tsee greek-accent-p)
     or U+0344 COMBINING GREEK DIALYTIKA TONOS,
     which is a dialytika and an accent."))
  (and (consp cps)
       (or (greek-accent-p (car cps))
           (equal (code-point-fix (car cps)) #x0344)
           (has-greek-accent-p (cdr cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define has-greek-dialytika-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has a dialytika [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, U+0308 COMBINING DIAERESIS
     or U+0344 COMBINING GREEK DIALYTIKA TONOS."))
  (and (consp cps)
       (or (equal (code-point-fix (car cps)) #x0308)
           (equal (code-point-fix (car cps)) #x0344)
           (has-greek-dialytika-p (cdr cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define has-greek-ypogegrammeni-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points has
          U+0345 COMBINING GREEK YPOGEGRAMMENI [ICU4X]."
  (and (consp cps)
       (or (equal (code-point-fix (car cps)) #x0345)
           (has-greek-ypogegrammeni-p (cdr cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define after-greek-letter-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the code points before a place, nearest first,
          are a Greek letter and then only its diacritics [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The diacritics that are passed over are those
     of @(tsee greek-diacritic-p) and U+0345."))
  (b* (((when (endp before)) nil)
       (cp (code-point-fix (car before))))
    (if (or (greek-diacritic-p cp)
            (equal cp #x0345))
        (after-greek-letter-p (cdr before) ver)
      (not (equal (greek-letter-class-kind
                   (code-point-greek-letter-class cp ver))
                  :none))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-diacritics-after ((after code-point-listp))
  :returns (diacritics code-point-listp)
  :short "The diacritics that follow a Greek vowel [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points after the vowel,
     up to the first that is neither
     a diacritic of @(tsee greek-diacritic-p) nor U+0345."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after))))
    (and (or (greek-diacritic-p cp)
             (equal cp #x0345))
         (cons cp (greek-diacritics-after (cdr after)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-diacritics-before ((before code-point-listp))
  :returns (diacritics code-point-listp)
  :short "The diacritics right before a place [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the place are given nearest first.
     The diacritics are those of @(tsee greek-diacritic-p),
     up to the first code point that is not one of them;
     U+0345 is not one of them."))
  (b* (((when (endp before)) nil)
       (cp (code-point-fix (car before))))
    (and (greek-diacritic-p cp)
         (cons cp (greek-diacritics-before (cdr before)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define greek-letter-class-before ((before code-point-listp) (ver versionp))
  :returns (class greek-letter-class-p)
  :short "The class of the code point that is before a place
          and the diacritics right before it [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the place are given nearest first.
     This is the class of the first code point
     that is not a diacritic of @(tsee greek-diacritic-p)
     (see @(tsee greek-diacritics-before)),
     and @(':none') if there is no such code point."))
  (b* (((when (endp before)) (greek-letter-class-none))
       (cp (code-point-fix (car before))))
    (if (greek-diacritic-p cp)
        (greek-letter-class-before (cdr before) ver)
      (code-point-greek-letter-class cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cased-across-case-ignorable-p ((cps code-point-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first code point of a list
          that is not case-ignorable is cased [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is how [ICU4X] looks for a cased letter
     before or after a code point.
     A code point that is both case-ignorable and cased
     is passed over."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (if (case-ignorable-p cp ver)
        (cased-across-case-ignorable-p (cdr cps) ver)
      (cased-p cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define greek-uppercase-mapping ((cp code-point-p)
                                 (before code-point-listp)
                                 (after code-point-listp)
                                 (ver versionp))
  :returns (mapping code-point-listp)
  :short "The uppercase of a code point in a string, for Greek [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the code point are given nearest first,
     and those after it in their order.")
   (xdoc::ul
    (xdoc::li
     "A diacritic of @(tsee greek-diacritic-p)
      that is after a Greek letter is removed.")
    (xdoc::li
     "A Greek vowel becomes its base letter, without its diacritics,
      except in the three cases that follow.
      The vowel has an accent, a dialytika or a ypogegrammeni
      if its code point has it
      or the diacritics after it have it
      (see @(tsee greek-diacritics-after)).")
    (xdoc::li
     "An iota or an upsilon whose code point has a dialytika
      becomes U+03AA or U+03AB.
      A dialytika that is a combining mark, or that another vowel has,
      is put after the letter as U+0308.")
    (xdoc::li
     "An iota or an upsilon without a dialytika
      gets one if the vowel before it has an accent and no dialytika:
      as U+0308 after the letter if that accent is a combining mark,
      and otherwise as U+03AA or U+03AB.
      The vowel before it is the code point before the diacritics
      that are right before the letter
      (see @(tsee greek-diacritics-before)).")
    (xdoc::li
     "An eta that has an accent and no ypogegrammeni,
      with no cased letter before it or after it,
      keeps the accent:
      it becomes U+0389 if the accent is in its code point,
      and U+0397 U+0301 otherwise.")
    (xdoc::li
     "If the code point of a vowel has a ypogegrammeni,
      U+0399 follows the letter.")
    (xdoc::li
     "A rho becomes U+03A1.")
    (xdoc::li
     "Any other code point has its uppercase mapping
      (see @(tsee uppercase-mapping)).")))
  (b* ((cp (code-point-fix cp))
       ((when (and (greek-diacritic-p cp)
                   (after-greek-letter-p before ver)))
        nil)
       (class (code-point-greek-letter-class cp ver)))
    (greek-letter-class-case
     class
     :none (uppercase-mapping cp ver)
     :consonant (if class.rho
                    (list #x03A1)
                  (uppercase-mapping cp ver))
     :vowel
     (b* ((marks (greek-diacritics-after after))
          (accented (or class.accented (has-greek-accent-p marks)))
          (dialytika (or class.dialytika (has-greek-dialytika-p marks)))
          (ypogegrammeni (or class.ypogegrammeni
                             (has-greek-ypogegrammeni-p marks)))
          (iota-or-upsilon (or (equal class.base #x0399)
                               (equal class.base #x03A5)))
          ;; the vowel before, if it has an accent and no dialytika
          (marks-before (greek-diacritics-before before))
          (class-before (greek-letter-class-before before ver))
          (separate? (and iota-or-upsilon
                          (not dialytika)
                          (not (has-greek-dialytika-p marks-before))
                          (greek-letter-class-case
                           class-before
                           :vowel (not class-before.dialytika)
                           :otherwise nil)))
          (separate-with-mark? (and separate?
                                    (has-greek-accent-p marks-before)))
          (separate-in-letter? (and separate?
                                    (not separate-with-mark?)
                                    (greek-letter-class-case
                                     class-before
                                     :vowel class-before.accented
                                     :otherwise nil)))
          ;; the letter
          (in-letter? (and iota-or-upsilon
                           (or class.dialytika separate-in-letter?)))
          (letter
           (cond ((equal class.base #x0397)
                  (if (and accented
                           (not ypogegrammeni)
                           (not (cased-across-case-ignorable-p after ver))
                           (not (cased-across-case-ignorable-p before ver)))
                      (if class.accented
                          (list #x0389)
                        (list #x0397 #x0301))
                    (list #x0397)))
                 (in-letter?
                  (list (if (equal class.base #x0399) #x03AA #x03AB)))
                 (t (list class.base)))))
       (append letter
               (and (or dialytika separate-with-mark?)
                    (not in-letter?)
                    (list #x0308))
               (and class.ypogegrammeni (list #x0399))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-uppercase-greek-from ((before code-point-listp)
                                 (cps code-point-listp)
                                 (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The uppercase of the rest of a string, for Greek [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the code points that are left to convert,
     and the list @('before') the code points of the string before them,
     the nearest first;
     these are part of the context of the code points,
     and are not converted.
     See @(tsee to-uppercase-greek)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (greek-uppercase-mapping cp before (cdr cps) ver)
            (to-uppercase-greek-from (cons cp (code-point-list-fix before))
                                     (cdr cps)
                                     ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-uppercase-greek-from
    :hints (("Goal"
             :induct (to-uppercase-greek-from before cps ver)
             :expand ((to-uppercase-greek-from before cps ver)
                      (to-uppercase-greek-from
                       (code-point-list-fix before) cps ver)
                      (to-uppercase-greek-from
                       before (code-point-list-fix cps) ver)
                      (to-uppercase-greek-from
                       before cps (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define to-uppercase-greek ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The uppercase of a string, for Greek [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each code point is replaced by its uppercase for Greek
     (see @(tsee greek-uppercase-mapping)),
     which looks at the code points around it
     as they are in the string that is converted."))
  (to-uppercase-greek-from nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-uppercase-armenian ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The uppercase of a string, for Armenian [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+0587 ARMENIAN SMALL LIGATURE ECH YIWN
     becomes U+0535 ARMENIAN CAPITAL LETTER ECH
     and U+054E ARMENIAN CAPITAL LETTER VEW.
     Every other code point has its uppercase mapping
     (see @(tsee uppercase-mapping)),
     which for U+0587 is U+0535 and
     U+0552 ARMENIAN CAPITAL LETTER YIWN."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (if (equal cp #x0587)
                (list #x0535 #x054E)
              (uppercase-mapping cp ver))
            (to-uppercase-armenian (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-uppercase-armenian
    :hints (("Goal"
             :induct (to-uppercase-armenian cps ver)
             :expand ((to-uppercase-armenian cps ver)
                      (to-uppercase-armenian (code-point-list-fix cps) ver)
                      (to-uppercase-armenian cps (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define icu-to-uppercase ((cps code-point-listp)
                          (language icu-case-language-p)
                          (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The uppercase of a string for a language [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a language of @('SpecialCasing.txt'),
     this is the conversion of @(tsee to-uppercase-for-language);
     for Greek, that of @(tsee to-uppercase-greek);
     for Armenian, that of @(tsee to-uppercase-armenian);
     and otherwise the default conversion, @(tsee to-uppercase)."))
  (icu-case-language-case
   language
   :special-casing (to-uppercase-for-language cps language.language ver)
   :greek (to-uppercase-greek cps ver)
   :armenian (to-uppercase-armenian cps ver)
   :otherwise (to-uppercase cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define icu-to-lowercase ((cps code-point-listp)
                          (language icu-case-language-p)
                          (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The lowercase of a string for a language [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a language of @('SpecialCasing.txt'),
     this is the conversion of @(tsee to-lowercase-for-language),
     and otherwise the default conversion, @(tsee to-lowercase)."))
  (icu-case-language-case
   language
   :special-casing (to-lowercase-for-language cps language.language ver)
   :otherwise (to-lowercase cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum icu-leading-adjustment
  :short "Fixtype of the three ways in which the titlecase of a segment
          of [ICU4X] finds the code point to make titlecase."
  :long
  (xdoc::topstring
   (xdoc::ul
    (xdoc::li "@(':none'): the first code point of the segment.")
    (xdoc::li "@(':auto'): the first code point that is a letter,
               a number, a symbol or a private use code point,
               by its @('General_Category').
               This is the default of [ICU4X].")
    (xdoc::li "@(':to-cased'): the first code point that is cased."))
   (xdoc::p
    "[ICU4X] has a second operation for the titlecase of a segment,
     which does not use the general categories:
     in it, @(':auto') is @(':to-cased')."))
  (:none ())
  (:auto ())
  (:to-cased ())
  :pred icu-leading-adjustment-p)

;;;;;;;;;;;;;;;;;;;;

(define icu-titlecase-lead-p ((cp code-point-p)
                              (adjustment icu-leading-adjustment-p)
                              (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point can be the one that the titlecase
          of a segment makes titlecase [ICU4X],
          in a version of Unicode."
  (icu-leading-adjustment-case
   adjustment
   :none t
   :auto (b* ((gc (code-point-general-category cp ver)))
           (or (general-category-letter-p gc)
               (general-category-number-p gc)
               (general-category-symbol-p gc)
               (equal gc (general-category-private-use))))
   :to-cased (cased-p cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define dutch-j-marks ((after code-point-listp) (ver versionp))
  :returns (mv (yes/no booleanp)
               (acute booleanp))
  :short "Check if the code points after a letter J
          are acute accents and then a starter or the end [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, the letter has no combining mark
     other than U+0301 COMBINING ACUTE ACCENT.
     The second result says whether it has that accent."))
  (b* (((when (endp after)) (mv t nil))
       (cp (code-point-fix (car after)))
       ((when (equal cp #x0301))
        (b* (((mv yes/no &) (dutch-j-marks (cdr after) ver)))
          (mv yes/no t)))
       ((when (starter-p cp ver)) (mv t nil)))
    (mv nil nil))
  :hooks nil

  ///

  (fty::deffixequiv dutch-j-marks
    :hints (("Goal"
             :induct (dutch-j-marks after ver)
             :expand ((dutch-j-marks after ver)
                      (dutch-j-marks (code-point-list-fix after) ver)
                      (dutch-j-marks after (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define dutch-ij-length ((cps code-point-listp) (ver versionp))
  :returns (length natp :rule-classes :type-prescription)
  :short "The number of the code points of a Dutch IJ
          at the start of a string, without the marks of the J [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is 0 if the string does not start with a Dutch IJ.
     Otherwise it is 2 or 3: the string starts with")
   (xdoc::ul
    (xdoc::li
     "a letter I: @('i') or @('I'),
      with or without one U+0301 COMBINING ACUTE ACCENT after it,
      or U+00ED or U+00CD, which have the accent;")
    (xdoc::li
     "a letter J: @('j') or @('J');")
    (xdoc::li
     "any number of U+0301, and then a starter or the end of the string
      (see @(tsee dutch-j-marks))."))
   (xdoc::p
    "Both letters have an acute accent, or neither has."))
  (b* (((when (endp cps)) 0)
       (i (code-point-fix (car cps)))
       (plain? (and (member i '(#x69 #x49)) t))
       (precomposed? (and (member i '(#xED #xCD)) t))
       ((unless (or plain? precomposed?)) 0)
       (combining? (and plain?
                        (consp (cdr cps))
                        (equal (code-point-fix (cadr cps)) #x0301)))
       (rest (if combining? (cddr cps) (cdr cps)))
       ((unless (and (consp rest)
                     (member (code-point-fix (car rest)) '(#x6A #x4A))))
        0)
       ((mv marks? j-acute) (dutch-j-marks (cdr rest) ver))
       ((unless (and marks?
                     (equal j-acute (or precomposed? combining?))))
        0))
    (if combining? 3 2))
  :hooks (:fix)

  ///

  (defrule dutch-ij-length-bound
    (<= (dutch-ij-length cps ver) (len cps))
    :rule-classes :linear
    :enable len)

  (defruled dutch-ij-length-possibilities
    (member-equal (dutch-ij-length cps ver) '(0 2 3))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define after-leading-capital-i-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the casing context @('After_I')
          with the letter I at the start of the text [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points before the code point,
     the nearest first.
     This is @(tsee after-i-p), with one more condition:
     nothing is before the U+0049 LATIN CAPITAL LETTER I."))
  (b* (((when (endp before)) nil)
       (cp (code-point-fix (car before)))
       ((when (equal cp #x0049)) (endp (cdr before)))
       (ccc (canonical-combining-class cp ver))
       ((when (or (equal ccc 0)
                  (equal ccc 230)))
        nil))
    (after-leading-capital-i-p (cdr before) ver))
  :hooks nil

  ///

  (fty::deffixequiv after-leading-capital-i-p
    :hints (("Goal"
             :induct (after-leading-capital-i-p before ver)
             :expand ((after-leading-capital-i-p before ver)
                      (after-leading-capital-i-p
                       (code-point-list-fix before) ver)))))

  (defrule after-i-p-when-after-leading-capital-i-p
    (implies (after-leading-capital-i-p before ver)
             (after-i-p before ver))
    :induct t
    :enable after-i-p))

;;;;;;;;;;;;;;;;;;;;

(define icu-title-lowercase-mapping ((cp code-point-p)
                                     (before code-point-listp)
                                     (after code-point-listp)
                                     (language icu-case-language-p)
                                     (ver versionp))
  :returns (mapping code-point-listp)
  :short "The lowercase of a code point after the start of a segment
          that is converted to titlecase, for a language [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the code points of the segment
     from the one that is made titlecase to this one, the nearest first,
     and the list @('after') those after this one.")
   (xdoc::p
    "This is the lowercase mapping in context:
     for a language of @('SpecialCasing.txt'),
     that of @(tsee lowercase-mapping-for-language),
     and otherwise @(tsee lowercase-mapping-in-context).
     There is one exception, for Turkish and Azerbaijani.
     In these languages U+0307 COMBINING DOT ABOVE
     is removed in the context @('After_I');
     [ICU4X] keeps it when the letter I of that context
     is the code point that is made titlecase
     (see @(tsee after-leading-capital-i-p))."))
  (b* ((cp (code-point-fix cp)))
    (icu-case-language-case
     language
     :special-casing
     (if (and (equal cp #x0307)
              (casing-language-case language.language
                                    :lithuanian nil
                                    :turkish t
                                    :azerbaijani t)
              (after-leading-capital-i-p before ver))
         (list cp)
       (lowercase-mapping-for-language cp before after language.language ver))
     :otherwise (lowercase-mapping-in-context cp before after ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define icu-title-lowercase-from ((before code-point-listp)
                                  (cps code-point-listp)
                                  (language icu-case-language-p)
                                  (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The lowercase of the rest of a segment
          that is converted to titlecase, for a language [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the code points that are left to convert,
     and the list @('before') the code points of the segment
     from the one that is made titlecase to them, the nearest first.
     Each code point is replaced by its mapping
     (see @(tsee icu-title-lowercase-mapping))."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (icu-title-lowercase-mapping cp before (cdr cps) language ver)
            (icu-title-lowercase-from (cons cp (code-point-list-fix before))
                                      (cdr cps)
                                      language
                                      ver)))
  :hooks nil

  ///

  (fty::deffixequiv icu-title-lowercase-from
    :hints (("Goal"
             :induct (icu-title-lowercase-from before cps language ver)
             :expand ((icu-title-lowercase-from before cps language ver)
                      (icu-title-lowercase-from
                       (code-point-list-fix before) cps language ver)
                      (icu-title-lowercase-from
                       before (code-point-list-fix cps) language ver)
                      (icu-title-lowercase-from
                       before cps (icu-case-language-fix language) ver)
                      (icu-title-lowercase-from
                       before cps language (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define icu-titlecase-mapping ((cp code-point-p)
                               (after code-point-listp)
                               (language icu-case-language-p)
                               (ver versionp))
  :returns (mapping code-point-listp)
  :short "The titlecase of the code point that starts a segment,
          for a language [ICU4X], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a language of @('SpecialCasing.txt'),
     this is the mapping of @(tsee titlecase-mapping-for-language),
     with nothing before the code point.
     For Armenian, the titlecase of
     U+0587 ARMENIAN SMALL LIGATURE ECH YIWN
     is U+0535 ARMENIAN CAPITAL LETTER ECH
     and U+057E ARMENIAN SMALL LETTER VEW.
     Otherwise it is the default @(tsee titlecase-mapping),
     which for U+0587 is U+0535 and
     U+0582 ARMENIAN SMALL LETTER YIWN."))
  (b* ((cp (code-point-fix cp)))
    (icu-case-language-case
     language
     :special-casing
     (titlecase-mapping-for-language cp nil after language.language ver)
     :armenian (if (equal cp #x0587)
                   (list #x0535 #x057E)
                 (titlecase-mapping cp ver))
     :otherwise (titlecase-mapping cp ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define icu-titlecase-segment ((cps code-point-listp)
                               (language icu-case-language-p)
                               (adjustment icu-leading-adjustment-p)
                               (lowercase-rest booleanp)
                               (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The titlecase of a segment of text for a language,
          with two options [ICU4X], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the one that is made titlecase
     (see @(tsee icu-leading-adjustment)) stay as they are;
     if no code point can be made titlecase, they all do.
     That code point gets its titlecase
     (see @(tsee icu-titlecase-mapping)).
     For Dutch, if a Dutch IJ starts there
     (see @(tsee dutch-ij-length)),
     its letter J becomes @('J') too.
     The code points after these are made lowercase
     if the last option is true
     (see @(tsee icu-title-lowercase-from)),
     and stay as they are otherwise.
     The mappings look only at the code points of the segment
     from the one that is made titlecase on.")
   (xdoc::p
    "[ICU4X] does not find the segments of a text:
     the caller does, for example with the word boundaries
     of @(see word-boundaries)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((unless (icu-titlecase-lead-p cp adjustment ver))
        (cons cp
              (icu-titlecase-segment (cdr cps)
                                     language
                                     adjustment
                                     lowercase-rest
                                     ver)))
       (cps (code-point-list-fix cps))
       (ij (icu-case-language-case language
                                   :dutch (dutch-ij-length cps ver)
                                   :otherwise 0))
       (start (if (equal ij 0) 1 ij))
       (title (if (equal ij 0)
                  (icu-titlecase-mapping cp (cdr cps) language ver)
                (append (titlecase-mapping cp ver)
                        (and (equal ij 3) (list #x0301))
                        (list #x4A))))
       (rest (nthcdr start cps)))
    (append title
            (if lowercase-rest
                (icu-title-lowercase-from (rev (take start cps))
                                          rest
                                          language
                                          ver)
              rest)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil

  ///

  (fty::deffixequiv icu-titlecase-segment
    :hints (("Goal"
             :induct (icu-titlecase-segment
                      cps language adjustment lowercase-rest ver)
             :expand ((icu-titlecase-segment
                       cps language adjustment lowercase-rest ver)
                      (icu-titlecase-segment
                       (code-point-list-fix cps)
                       language adjustment lowercase-rest ver)
                      (icu-titlecase-segment
                       cps (icu-case-language-fix language)
                       adjustment lowercase-rest ver)
                      (icu-titlecase-segment
                       cps language (icu-leading-adjustment-fix adjustment)
                       lowercase-rest ver)
                      (icu-titlecase-segment
                       cps language adjustment
                       (acl2::bool-fix lowercase-rest) ver)
                      (icu-titlecase-segment
                       cps language adjustment lowercase-rest
                       (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define icu-case-closure-code-points ((cp code-point-p) (ver versionp))
  :returns (cps code-point-listp)
  :short "The code points of the case closure of a code point [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the other code points
     that have the same simple case folding as the code point
     (see @(tsee simple-case-equivalents)).
     The code point is not one of them."))
  (remove-equal (code-point-fix cp)
                (simple-case-equivalents cp ver))
  :hooks (:fix)

  ///

  (defrule member-equal-of-icu-case-closure-code-points
    (iff (member-equal cp1 (icu-case-closure-code-points cp2 ver))
         (and (code-point-p cp1)
              (not (equal cp1 (code-point-fix cp2)))
              (simple-case-equivalent-p cp1 cp2 ver))))

  (defrulel no-duplicatesp-equal-of-remove-equal-when-no-duplicatesp-equal
    (implies (no-duplicatesp-equal x)
             (no-duplicatesp-equal (remove-equal a x)))
    :induct t
    :enable (remove-equal no-duplicatesp-equal))

  (defrule no-duplicatesp-equal-of-icu-case-closure-code-points
    (no-duplicatesp-equal (icu-case-closure-code-points cp ver)))

  (defruled icu-case-closure-code-points-symmetric
    (implies (and (code-point-p cp1)
                  (code-point-p cp2))
             (iff (member-equal cp1 (icu-case-closure-code-points cp2 ver))
                  (member-equal cp2 (icu-case-closure-code-points cp1 ver))))
    :disable icu-case-closure-code-points))

;;;;;;;;;;;;;;;;;;;;

(define icu-case-closure-string ((cp code-point-p) (ver versionp))
  :returns (string code-point-listp)
  :short "The string of the case closure of a code point [ICU4X],
          if there is one, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the full case folding of the code point,
     if it has more than one code point;
     otherwise the result is the empty list,
     and the case closure has no string."))
  (b* ((folding (full-case-folding cp ver)))
    (and (consp folding)
         (consp (cdr folding))
         folding))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-points-with-folding-string ((cps code-point-listp)
                                         (ver versionp))
  :returns (sources code-point-listp)
  :short "The code points of a list whose full case folding
          has more than one code point, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the case closure of a string of [ICU4X]
     (see @(tsee icu-string-case-closure))."))
  (cond ((endp cps) nil)
        ((icu-case-closure-string (car cps) ver)
         (cons (code-point-fix (car cps))
               (code-points-with-folding-string (cdr cps) ver)))
        (t (code-points-with-folding-string (cdr cps) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection folding-string-source-tables
  :short "The code points whose full case folding
          has more than one code point, for each version."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are for the case closure of a string of [ICU4X]
     (see @(tsee icu-string-case-closure)).")
   (xdoc::p
    "The lists are defined with @(tsee defconsts), not @(tsee defconst):
     they are computed when this book is certified
     and kept in its certificate,
     so they are not computed again each time the book is included."))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defconsts *folding-string-sources-v16.0.0*
    (code-points-with-folding-string (all-code-points) (version-v16.0.0)))

  (defconsts *folding-string-sources-v17.0.0*
    (code-points-with-folding-string (all-code-points) (version-v17.0.0)))

  (defconsts *folding-string-sources-v18.0.0*
    (code-points-with-folding-string (all-code-points) (version-v18.0.0)))

  (assert-event
   (and (code-point-listp *folding-string-sources-v16.0.0*)
        (code-point-listp *folding-string-sources-v17.0.0*)
        (code-point-listp *folding-string-sources-v18.0.0*))))

;;;;;;;;;;;;;;;;;;;;

(define folding-string-sources ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points whose full case folding
          has more than one code point, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the case closure of a string of [ICU4X]
     (see @(tsee icu-string-case-closure))."))
  (version-case ver
                :v16.0.0 *folding-string-sources-v16.0.0*
                :v17.0.0 *folding-string-sources-v17.0.0*
                :v18.0.0 *folding-string-sources-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define code-points-folding-to ((string code-point-listp)
                                (cps code-point-listp)
                                (ver versionp))
  :returns (sources code-point-listp)
  :short "The code points of a list whose full case folding
          is a given string, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the case closure of a string of [ICU4X]
     (see @(tsee icu-string-case-closure))."))
  (cond ((endp cps) nil)
        ((equal (full-case-folding (car cps) ver)
                (code-point-list-fix string))
         (cons (code-point-fix (car cps))
               (code-points-folding-to string (cdr cps) ver)))
        (t (code-points-folding-to string (cdr cps) ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define simple-case-equivalents-of-list ((cps code-point-listp)
                                         (ver versionp))
  :returns (all code-point-listp)
  :short "The code points that have the same simple case folding
          as some code point of a list, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the case closure of a string of [ICU4X]
     (see @(tsee icu-string-case-closure)).
     The result has no duplicates.
     It has the code points of the list."))
  (if (endp cps)
      nil
    (union-equal (simple-case-equivalents (car cps) ver)
                 (simple-case-equivalents-of-list (cdr cps) ver)))
  :hooks (:fix)

  ///

  (defrulel no-duplicatesp-equal-of-union-equal-when-no-duplicatesp-equal
    (implies (and (no-duplicatesp-equal x)
                  (no-duplicatesp-equal y))
             (no-duplicatesp-equal (union-equal x y)))
    :induct t
    :enable (union-equal no-duplicatesp-equal))

  (defrule no-duplicatesp-equal-of-simple-case-equivalents-of-list
    (no-duplicatesp-equal (simple-case-equivalents-of-list cps ver))
    :induct t)

  (defrule member-equal-of-simple-case-equivalents-of-list-when-member-equal
    (implies (and (member-equal cp cps)
                  (code-point-p cp))
             (member-equal cp (simple-case-equivalents-of-list cps ver)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define icu-string-case-closure ((string code-point-listp) (ver versionp))
  :returns (closure code-point-listp)
  :short "The code points of the case closure of a string [ICU4X],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the string has more than one code point
     and is the full case folding of some code points,
     the result has those code points and the code points
     of their case closures
     (see @(tsee icu-case-closure-code-points)),
     without duplicates.
     Otherwise the result is the empty list,
     and [ICU4X] says that it has found nothing.")
   (xdoc::p
    "[ICU4X] says that the string itself is not in the closure.
     The string of the case closure of each of those code points
     (see @(tsee icu-case-closure-string)) is the string itself,
     so the closure has no strings."))
  (and (consp string)
       (consp (cdr string))
       (simple-case-equivalents-of-list
        (code-points-folding-to string (folding-string-sources ver) ver)
        ver))
  :hooks (:fix)

  ///

  (defrule no-duplicatesp-equal-of-icu-string-case-closure
    (no-duplicatesp-equal (icu-string-case-closure string ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define no-greek-letter-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that no code point of a list is a Greek letter
          for the Greek uppercase of [ICU4X], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, the class of each
     (see @(tsee code-point-greek-letter-class)) is @(':none')."))
  (b* (((when (endp cps)) t)
       (cp (code-point-fix (car cps))))
    (and (equal (greek-letter-class-kind
                 (code-point-greek-letter-class cp ver))
                :none)
         (no-greek-letter-p (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv no-greek-letter-p
    :hints (("Goal"
             :induct (no-greek-letter-p cps ver)
             :expand ((no-greek-letter-p cps ver)
                      (no-greek-letter-p (code-point-list-fix cps) ver)
                      (no-greek-letter-p cps (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(defsection icu-case-conversion-theorems
  :short "Theorems about the case conversions of [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The uppercase for Greek of a string without Greek letters
     is its default uppercase:
     the diacritics are removed only after a Greek letter.")
   (xdoc::p
    "The theorems about the case closure are with its definitions:
     a code point is in the case closure of another
     exactly when the two are different
     and have the same simple case folding,
     so the relation is symmetric
     (see @(tsee icu-case-closure-code-points));
     and the closures have no duplicates."))

  (defrulel not-after-greek-letter-p-when-no-greek-letter-p
    (implies (no-greek-letter-p before ver)
             (not (after-greek-letter-p before ver)))
    :induct t
    :enable (no-greek-letter-p
             after-greek-letter-p))

  (defrulel greek-uppercase-mapping-when-no-greek-letter-p
    (implies (and (no-greek-letter-p before ver)
                  (code-point-p cp)
                  (equal (greek-letter-class-kind
                          (code-point-greek-letter-class cp ver))
                         :none))
             (equal (greek-uppercase-mapping cp before after ver)
                    (uppercase-mapping cp ver)))
    :enable greek-uppercase-mapping)

  (defrule to-uppercase-greek-from-when-no-greek-letter-p
    (implies (and (no-greek-letter-p before ver)
                  (no-greek-letter-p cps ver))
             (equal (to-uppercase-greek-from before cps ver)
                    (to-uppercase cps ver)))
    :induct (to-uppercase-greek-from before cps ver)
    :enable (to-uppercase-greek-from
             to-uppercase
             no-greek-letter-p))

  (defrule to-uppercase-greek-when-no-greek-letter-p
    (implies (no-greek-letter-p cps ver)
             (equal (to-uppercase-greek cps ver)
                    (to-uppercase cps ver)))
    :enable (to-uppercase-greek
             no-greek-letter-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection icu-case-conversion-examples
  :short "Examples of the case conversions of [ICU4X]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.
     [ICU4X] gives the same results.")
   (xdoc::p
    "The uppercase for Greek.
     In the first word the first letter is
     U+03AC GREEK SMALL LETTER ALPHA WITH TONOS:
     the accent is removed, where the default uppercase keeps it,
     as U+0386 GREEK CAPITAL LETTER ALPHA WITH TONOS.
     In the second word U+03AC is before
     U+03B9 GREEK SMALL LETTER IOTA,
     which becomes U+03AA GREEK CAPITAL LETTER IOTA WITH DIALYTIKA.
     When the accent of the alpha is U+0301 COMBINING ACUTE ACCENT,
     the iota becomes U+0399 GREEK CAPITAL LETTER IOTA
     and U+0308 COMBINING DIAERESIS.
     U+0390 GREEK SMALL LETTER IOTA WITH DIALYTIKA AND TONOS
     keeps its dialytika, as U+03AA,
     and so does U+03B0 GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND TONOS,
     as U+03AB;
     U+03C5 GREEK SMALL LETTER UPSILON with U+0308 and U+0301
     keeps U+0308.
     U+03AE GREEK SMALL LETTER ETA WITH TONOS alone
     keeps its accent, as U+0389,
     and U+03B7 GREEK SMALL LETTER ETA with U+0301 keeps U+0301;
     in a word the eta loses its accent.
     U+1FB4 GREEK SMALL LETTER ALPHA WITH OXIA AND YPOGEGRAMMENI
     becomes U+0391 GREEK CAPITAL LETTER ALPHA and U+0399.
     U+1FE5 GREEK SMALL LETTER RHO WITH DASIA
     becomes U+03A1 GREEK CAPITAL LETTER RHO,
     where the default uppercase is
     U+1FEC GREEK CAPITAL LETTER RHO WITH DASIA.")
   (xdoc::p
    "U+0587 ARMENIAN SMALL LIGATURE ECH YIWN
     has an uppercase and a titlecase for Armenian,
     and others by default.")
   (xdoc::p
    "The titlecase of a segment.
     With the adjustment @(':none'),
     a segment that starts with an apostrophe is not changed,
     and with @(':auto') its first letter is made titlecase.
     A segment that starts with two digits is not changed
     with @(':auto'): a digit is a number, and has no titlecase;
     with @(':to-cased') its first letter is made titlecase.
     The code points after the first are made lowercase,
     or stay as they are.")
   (xdoc::p
    "The Dutch IJ.
     For Dutch both letters are made titlecase, and by default the first;
     they are also when the rest is not made lowercase.
     The two letters can have an acute accent each,
     as U+0301 or in U+00ED LATIN SMALL LETTER I WITH ACUTE.
     When one has the accent and the other has not,
     or when the J has U+0300 COMBINING GRAVE ACCENT,
     only the first letter is made titlecase.")
   (xdoc::p
    "The Turkish titlecase of U+0049 LATIN CAPITAL LETTER I
     and U+0307 COMBINING DOT ABOVE keeps the dot,
     where the Turkish lowercase removes it;
     after another letter that is made titlecase, the dot is removed.
     The conversion to titlecase of the Unicode Standard,
     tailored for Turkish (see @(tsee to-titlecase-for-language)),
     removes the dot of U+0049 and U+0307.")
   (xdoc::p
    "The Turkish name of the city of Istanbul starts with
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     whose canonical decomposition is U+0049 and U+0307,
     so the name can be written in two ways
     that are canonically equivalent.
     The conversion to titlecase of [Unicode],
     tailored for Turkish or for Azerbaijani,
     leaves the name written with U+0130 as it is,
     and turns the name written with U+0049 and U+0307
     into a word that starts with U+0049 without the dot,
     which is not canonically equivalent to the first:
     its Turkish lowercase starts with
     U+0131 LATIN SMALL LETTER DOTLESS I,
     where that of the name starts with @('i').
     The titlecase of a segment of [ICU4X]
     leaves both spellings as they are.")
   (xdoc::p
    "The case closure.
     The closure of the letter s has the letter S
     and U+017F LATIN SMALL LETTER LONG S;
     that of the letter k has the letter K and U+212A KELVIN SIGN.
     The closure of U+00DF LATIN SMALL LETTER SHARP S
     has the string of two letters s.
     The closure of the letter I has the letter i only;
     that of U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
     has no code point, and the string of the letter i and U+0307;
     that of U+0131 LATIN SMALL LETTER DOTLESS I is empty.
     The closure of the string of the letters f, f and i
     has U+FB03 LATIN SMALL LIGATURE FFI;
     that of the letters s and t has
     U+FB05 LATIN SMALL LIGATURE LONG S T
     and U+FB06 LATIN SMALL LIGATURE ST.
     A string of one code point, and a string
     that is not a full case folding, have empty closures.")
   (xdoc::p
    "The closure of U+00DF has
     U+1E9E LATIN CAPITAL LETTER SHARP S,
     and from Unicode 18.0.0 also
     U+1DF95 LATIN SMALL LIGATURE LONG S WITH DESCENDER S."))

  (defrulel greek-uppercase-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (to-uppercase-greek
                   '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2) ver)
                  '(#x0391 #x0394 #x0399 #x039A #x039F #x03A3))
           (equal (to-uppercase
                   '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2) ver)
                  '(#x0386 #x0394 #x0399 #x039A #x039F #x03A3))
           (equal (to-uppercase-greek
                   '(#x039C #x03AC #x03B9 #x03BF #x03C2) ver)
                  '(#x039C #x0391 #x03AA #x039F #x03A3))
           (equal (to-uppercase-greek
                   '(#x039C #x03B1 #x0301 #x03B9 #x03BF #x03C2) ver)
                  '(#x039C #x0391 #x0399 #x0308 #x039F #x03A3))
           (equal (to-uppercase-greek
                   '(#x039C #x03B1 #x0390 #x03BF #x03C5) ver)
                  '(#x039C #x0391 #x03AA #x039F #x03A5))
           (equal (to-uppercase-greek '(#x03B0) ver) '(#x03AB))
           (equal (to-uppercase-greek '(#x03C5 #x0308 #x0301) ver)
                  '(#x03A5 #x0308))
           (equal (to-uppercase-greek '(#x03AE) ver) '(#x0389))
           (equal (to-uppercase-greek '(#x03B7 #x0301) ver) '(#x0397 #x0301))
           (equal (to-uppercase-greek
                   '(#x03AE #x03BB #x03B9 #x03BF #x03C2) ver)
                  '(#x0397 #x039B #x0399 #x039F #x03A3))
           (equal (to-uppercase-greek '(#x1FB4) ver) '(#x0391 #x0399))
           (equal (to-uppercase-greek '(#x1FE5) ver) '(#x03A1))
           (equal (to-uppercase '(#x1FE5) ver) '(#x1FEC))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule greek-uppercase-examples
    (and (equal (to-uppercase-greek
                 '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2) ver)
                '(#x0391 #x0394 #x0399 #x039A #x039F #x03A3))
         (equal (to-uppercase
                 '(#x03AC #x03B4 #x03B9 #x03BA #x03BF #x03C2) ver)
                '(#x0386 #x0394 #x0399 #x039A #x039F #x03A3))
         (equal (to-uppercase-greek
                 '(#x039C #x03AC #x03B9 #x03BF #x03C2) ver)
                '(#x039C #x0391 #x03AA #x039F #x03A3))
         (equal (to-uppercase-greek
                 '(#x039C #x03B1 #x0301 #x03B9 #x03BF #x03C2) ver)
                '(#x039C #x0391 #x0399 #x0308 #x039F #x03A3))
         (equal (to-uppercase-greek
                 '(#x039C #x03B1 #x0390 #x03BF #x03C5) ver)
                '(#x039C #x0391 #x03AA #x039F #x03A5))
         (equal (to-uppercase-greek '(#x03B0) ver) '(#x03AB))
         (equal (to-uppercase-greek '(#x03C5 #x0308 #x0301) ver)
                '(#x03A5 #x0308))
         (equal (to-uppercase-greek '(#x03AE) ver) '(#x0389))
         (equal (to-uppercase-greek '(#x03B7 #x0301) ver) '(#x0397 #x0301))
         (equal (to-uppercase-greek
                 '(#x03AE #x03BB #x03B9 #x03BF #x03C2) ver)
                '(#x0397 #x039B #x0399 #x039F #x03A3))
         (equal (to-uppercase-greek '(#x1FB4) ver) '(#x0391 #x0399))
         (equal (to-uppercase-greek '(#x1FE5) ver) '(#x03A1))
         (equal (to-uppercase '(#x1FE5) ver) '(#x1FEC)))
    :rule-classes nil
    :use greek-uppercase-examples-at-version-fix)

  (defrulel armenian-ligature-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (armenian (icu-case-language-armenian))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-to-uppercase '(#x0587) armenian ver) '(#x0535 #x054E))
           (equal (icu-to-uppercase '(#x0587) root ver) '(#x0535 #x0552))
           (equal (icu-titlecase-segment '(#x0587) armenian auto t ver)
                  '(#x0535 #x057E))
           (equal (icu-titlecase-segment '(#x0587) root auto t ver)
                  '(#x0535 #x0582))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule armenian-ligature-examples
    (b* ((armenian (icu-case-language-armenian))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-to-uppercase '(#x0587) armenian ver) '(#x0535 #x054E))
           (equal (icu-to-uppercase '(#x0587) root ver) '(#x0535 #x0552))
           (equal (icu-titlecase-segment '(#x0587) armenian auto t ver)
                  '(#x0535 #x057E))
           (equal (icu-titlecase-segment '(#x0587) root auto t ver)
                  '(#x0535 #x0582))))
    :rule-classes nil
    :use armenian-ligature-examples-at-version-fix)

  (defrulel icu-titlecase-segment-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (root (icu-case-language-root))
         (none (icu-leading-adjustment-none))
         (auto (icu-leading-adjustment-auto))
         (to-cased (icu-leading-adjustment-to-cased)))
      (and (equal (icu-titlecase-segment
                   '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074) root none t
                   ver)
                  '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074))
           (equal (icu-titlecase-segment
                   '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074) root auto t
                   ver)
                  '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074))
           (equal (icu-titlecase-segment
                   '(#x0034 #x0039 #x0065 #x0072 #x0073) root auto t ver)
                  '(#x0034 #x0039 #x0065 #x0072 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0034 #x0039 #x0065 #x0072 #x0073) root to-cased t ver)
                  '(#x0034 #x0039 #x0045 #x0072 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0068 #x0045 #x006C #x006C #x004F) root auto t ver)
                  '(#x0048 #x0065 #x006C #x006C #x006F))
           (equal (icu-titlecase-segment
                   '(#x0068 #x0045 #x006C #x006C #x004F) root auto nil ver)
                  '(#x0048 #x0045 #x006C #x006C #x004F))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule icu-titlecase-segment-examples
    (b* ((root (icu-case-language-root))
         (none (icu-leading-adjustment-none))
         (auto (icu-leading-adjustment-auto))
         (to-cased (icu-leading-adjustment-to-cased)))
      (and (equal (icu-titlecase-segment
                   '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074) root none t
                   ver)
                  '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074))
           (equal (icu-titlecase-segment
                   '(#x0027 #x0074 #x0077 #x0069 #x0078 #x0074) root auto t
                   ver)
                  '(#x0027 #x0054 #x0077 #x0069 #x0078 #x0074))
           (equal (icu-titlecase-segment
                   '(#x0034 #x0039 #x0065 #x0072 #x0073) root auto t ver)
                  '(#x0034 #x0039 #x0065 #x0072 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0034 #x0039 #x0065 #x0072 #x0073) root to-cased t ver)
                  '(#x0034 #x0039 #x0045 #x0072 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0068 #x0045 #x006C #x006C #x004F) root auto t ver)
                  '(#x0048 #x0065 #x006C #x006C #x006F))
           (equal (icu-titlecase-segment
                   '(#x0068 #x0045 #x006C #x006C #x004F) root auto nil ver)
                  '(#x0048 #x0045 #x006C #x006C #x004F))))
    :rule-classes nil
    :use icu-titlecase-segment-examples-at-version-fix)

  (defrulel dutch-ij-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (dutch (icu-case-language-dutch))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B) dutch
                   auto t ver)
                  '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B) root
                   auto t ver)
                  '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0053) dutch auto nil ver)
                  '(#x0049 #x004A #x0053))
           (equal (icu-titlecase-segment
                   '(#x0069 #x0301 #x006A #x0301 #x0053) dutch auto t ver)
                  '(#x0049 #x0301 #x004A #x0301 #x0073))
           (equal (icu-titlecase-segment
                   '(#x00ED #x006A #x0301 #x0053) dutch auto t ver)
                  '(#x00CD #x004A #x0301 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0301) dutch auto t ver)
                  '(#x0049 #x006A #x0301))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0300) dutch auto t ver)
                  '(#x0049 #x006A #x0300))
           (equal (dutch-ij-length '(#x0069 #x0301 #x006A #x0301 #x0053) ver)
                  3)
           (equal (dutch-ij-length '(#x0069 #x006A #x0300) ver) 0)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule dutch-ij-examples
    (b* ((dutch (icu-case-language-dutch))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B) dutch
                   auto t ver)
                  '(#x0049 #x004A #x006B #x0064 #x0069 #x006A #x006B))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x006B #x0064 #x0069 #x006A #x006B) root
                   auto t ver)
                  '(#x0049 #x006A #x006B #x0064 #x0069 #x006A #x006B))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0053) dutch auto nil ver)
                  '(#x0049 #x004A #x0053))
           (equal (icu-titlecase-segment
                   '(#x0069 #x0301 #x006A #x0301 #x0053) dutch auto t ver)
                  '(#x0049 #x0301 #x004A #x0301 #x0073))
           (equal (icu-titlecase-segment
                   '(#x00ED #x006A #x0301 #x0053) dutch auto t ver)
                  '(#x00CD #x004A #x0301 #x0073))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0301) dutch auto t ver)
                  '(#x0049 #x006A #x0301))
           (equal (icu-titlecase-segment
                   '(#x0069 #x006A #x0300) dutch auto t ver)
                  '(#x0049 #x006A #x0300))
           (equal (dutch-ij-length '(#x0069 #x0301 #x006A #x0301 #x0053) ver)
                  3)
           (equal (dutch-ij-length '(#x0069 #x006A #x0300) ver) 0)))
    :rule-classes nil
    :use dutch-ij-examples-at-version-fix)

  (defrulel turkish-titlecase-dot-above-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (turkish (icu-case-language-special-casing
                   (casing-language-turkish)))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-titlecase-segment '(#x0049 #x0307) turkish auto t ver)
                  '(#x0049 #x0307))
           (equal (icu-to-lowercase '(#x0049 #x0307) turkish ver) '(#x0069))
           (equal (icu-titlecase-segment
                   '(#x0061 #x0049 #x0307) turkish auto t ver)
                  '(#x0041 #x0069))
           (equal (icu-titlecase-segment '(#x0049 #x0307) root auto t ver)
                  '(#x0049 #x0307))
           (equal (to-titlecase-for-language
                   '(#x0049 #x0307) (casing-language-turkish) ver)
                  '(#x0049))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkish-titlecase-dot-above-examples
    (b* ((turkish (icu-case-language-special-casing
                   (casing-language-turkish)))
         (root (icu-case-language-root))
         (auto (icu-leading-adjustment-auto)))
      (and (equal (icu-titlecase-segment '(#x0049 #x0307) turkish auto t ver)
                  '(#x0049 #x0307))
           (equal (icu-to-lowercase '(#x0049 #x0307) turkish ver) '(#x0069))
           (equal (icu-titlecase-segment
                   '(#x0061 #x0049 #x0307) turkish auto t ver)
                  '(#x0041 #x0069))
           (equal (icu-titlecase-segment '(#x0049 #x0307) root auto t ver)
                  '(#x0049 #x0307))
           (equal (to-titlecase-for-language
                   '(#x0049 #x0307) (casing-language-turkish) ver)
                  '(#x0049))))
    :rule-classes nil
    :use turkish-titlecase-dot-above-examples-at-version-fix)

  (defrulel turkish-titlecase-canonical-equivalence-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (precomposed
          '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (decomposed
          '(#x0049 #x0307 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (dotless '(#x0049 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (turkish (casing-language-turkish))
         (azerbaijani (casing-language-azerbaijani))
         (icu-turkish (icu-case-language-special-casing turkish))
         (icu-azerbaijani (icu-case-language-special-casing azerbaijani))
         (auto (icu-leading-adjustment-auto)))
      (and (canonical-equivalent-p precomposed decomposed ver)
           (not (canonical-equivalent-p precomposed dotless ver))
           (equal (to-titlecase-for-language precomposed turkish ver)
                  precomposed)
           (equal (to-titlecase-for-language decomposed turkish ver)
                  dotless)
           (equal (to-titlecase-for-language precomposed azerbaijani ver)
                  precomposed)
           (equal (to-titlecase-for-language decomposed azerbaijani ver)
                  dotless)
           (equal (icu-titlecase-segment precomposed icu-turkish auto t ver)
                  precomposed)
           (equal (icu-titlecase-segment decomposed icu-turkish auto t ver)
                  decomposed)
           (equal (icu-titlecase-segment
                   precomposed icu-azerbaijani auto t ver)
                  precomposed)
           (equal (icu-titlecase-segment
                   decomposed icu-azerbaijani auto t ver)
                  decomposed)
           (equal (to-lowercase-for-language precomposed turkish ver)
                  '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase-for-language decomposed turkish ver)
                  '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase-for-language dotless turkish ver)
                  '(#x0131 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkish-titlecase-canonical-equivalence-examples
    (b* ((precomposed
          '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (decomposed
          '(#x0049 #x0307 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (dotless '(#x0049 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
         (turkish (casing-language-turkish))
         (azerbaijani (casing-language-azerbaijani))
         (icu-turkish (icu-case-language-special-casing turkish))
         (icu-azerbaijani (icu-case-language-special-casing azerbaijani))
         (auto (icu-leading-adjustment-auto)))
      (and (canonical-equivalent-p precomposed decomposed ver)
           (not (canonical-equivalent-p precomposed dotless ver))
           (equal (to-titlecase-for-language precomposed turkish ver)
                  precomposed)
           (equal (to-titlecase-for-language decomposed turkish ver)
                  dotless)
           (equal (to-titlecase-for-language precomposed azerbaijani ver)
                  precomposed)
           (equal (to-titlecase-for-language decomposed azerbaijani ver)
                  dotless)
           (equal (icu-titlecase-segment precomposed icu-turkish auto t ver)
                  precomposed)
           (equal (icu-titlecase-segment decomposed icu-turkish auto t ver)
                  decomposed)
           (equal (icu-titlecase-segment
                   precomposed icu-azerbaijani auto t ver)
                  precomposed)
           (equal (icu-titlecase-segment
                   decomposed icu-azerbaijani auto t ver)
                  decomposed)
           (equal (to-lowercase-for-language precomposed turkish ver)
                  '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase-for-language decomposed turkish ver)
                  '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase-for-language dotless turkish ver)
                  '(#x0131 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))))
    :rule-classes nil
    :use turkish-titlecase-canonical-equivalence-examples-at-version-fix)

  (defrulel icu-case-closure-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (icu-case-closure-code-points #x0073 ver) '(#x0053 #x017F))
           (equal (icu-case-closure-code-points #x006B ver) '(#x004B #x212A))
           (equal (icu-case-closure-string #x006B ver) nil)
           (equal (icu-case-closure-string #x00DF ver) '(#x0073 #x0073))
           (equal (icu-case-closure-code-points #x0049 ver) '(#x0069))
           (equal (icu-case-closure-code-points #x0130 ver) nil)
           (equal (icu-case-closure-string #x0130 ver) '(#x0069 #x0307))
           (equal (icu-case-closure-code-points #x0131 ver) nil)
           (equal (icu-case-closure-string #x0131 ver) nil)
           (equal (icu-string-case-closure '(#x0066 #x0066 #x0069) ver)
                  '(#xFB03))
           (equal (icu-string-case-closure '(#x0073 #x0074) ver)
                  '(#xFB06 #xFB05))
           (equal (icu-string-case-closure '(#x0073) ver) nil)
           (equal (icu-string-case-closure '(#x0061 #x0062) ver) nil)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule icu-case-closure-examples
    (and (equal (icu-case-closure-code-points #x0073 ver) '(#x0053 #x017F))
         (equal (icu-case-closure-code-points #x006B ver) '(#x004B #x212A))
         (equal (icu-case-closure-string #x006B ver) nil)
         (equal (icu-case-closure-string #x00DF ver) '(#x0073 #x0073))
         (equal (icu-case-closure-code-points #x0049 ver) '(#x0069))
         (equal (icu-case-closure-code-points #x0130 ver) nil)
         (equal (icu-case-closure-string #x0130 ver) '(#x0069 #x0307))
         (equal (icu-case-closure-code-points #x0131 ver) nil)
         (equal (icu-case-closure-string #x0131 ver) nil)
         (equal (icu-string-case-closure '(#x0066 #x0066 #x0069) ver)
                '(#xFB03))
         (equal (icu-string-case-closure '(#x0073 #x0074) ver)
                '(#xFB06 #xFB05))
         (equal (icu-string-case-closure '(#x0073) ver) nil)
         (equal (icu-string-case-closure '(#x0061 #x0062) ver) nil))
    :rule-classes nil
    :use icu-case-closure-examples-at-version-fix)

  (defrule icu-case-closure-of-sharp-s-by-version
    (and (equal (icu-case-closure-code-points #x00DF (version-v16.0.0))
                '(#x1E9E))
         (equal (icu-case-closure-code-points #x00DF (version-v17.0.0))
                '(#x1E9E))
         (equal (icu-case-closure-code-points #x00DF (version-v18.0.0))
                '(#x1E9E #x1DF95))
         (equal (icu-string-case-closure '(#x0073 #x0073) (version-v17.0.0))
                '(#x00DF #x1E9E))
         (equal (icu-string-case-closure '(#x0073 #x0073) (version-v18.0.0))
                '(#x00DF #x1E9E #x1DF95)))
    :rule-classes nil))
