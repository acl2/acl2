; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "versions")
(include-book "special-casing-tables")
(include-book "casing-contexts")
(include-book "case-conversions")

(include-book "data/v16.0.0/case-mappings")
(include-book "data/v17.0.0/case-mappings")
(include-book "data/v18.0.0/case-mappings")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ tailored-case-conversions
  :parents (case-conversions)
  :short "The case conversions of strings
          tailored for Lithuanian, Turkish and Azerbaijani."
  :long
  (xdoc::topstring
   (xdoc::p
    "The default case conversions (see @(see case-conversions))
     are meant for use where no tailoring
     for a language is wanted,
     and the Unicode Standard allows them to be tailored
     [Unicode, Section 3.13].
     The file @('SpecialCasing.txt') of the Unicode Character Database
     has data for the tailoring of three languages:
     the lines whose list of conditions has a language
     (see @(see special-casing-tables)).
     Here are the three conversions with those lines.
     A tailoring that is not in that file is not here:
     the Unicode Standard names, for example,
     the removal of accents in the uppercase of Greek,
     and it refers to the Common Locale Data Repository for such rules.")
   (xdoc::p
    "A line with a language gives the three mappings of a code point.
     They take the place of the mappings of the default conversions
     when the string is in that language
     and the other conditions of the line,
     which are casing contexts (see @(see casing-contexts)),
     are true of the character in the string that is converted.
     Otherwise a character is converted as by default.
     The file has at most one line for a code point and a language
     (see @(see tailored-case-conversion-theorems)).")
   (xdoc::p
    "In Turkish and Azerbaijani,
     U+0069 LATIN SMALL LETTER I and
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
     are the two cases of one letter,
     and so are U+0131 LATIN SMALL LETTER DOTLESS I
     and U+0049 LATIN CAPITAL LETTER I.
     In Lithuanian, the lowercase of a capital I or J
     that has an accent above
     gets a U+0307 COMBINING DOT ABOVE before the accent,
     and the uppercase of a small letter with a soft dot
     loses such a dot.
     See @(see tailored-case-conversion-examples).")
   (xdoc::p
    "The conversions are @(tsee to-lowercase-for-language),
     @(tsee to-uppercase-for-language)
     and @(tsee to-titlecase-for-language).
     They are the rules R1, R2 and R3 of [Unicode, Section 3.13.2]
     with the mappings of the language:
     see @(tsee lowercase-mapping-for-language),
     @(tsee uppercase-mapping-for-language)
     and @(tsee titlecase-mapping-for-language)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define language-special-casings ((ver versionp))
  :returns (lines language-special-casing-listp)
  :short "The lines of @('SpecialCasing.txt')
          whose conditions include a language,
          in the order of the file,
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *language-special-casing-v16.0.0*
                :v17.0.0 *language-special-casing-v17.0.0*
                :v18.0.0 *language-special-casing-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define language-special-casing-lookup ((cp code-point-p)
                                        (language casing-language-p)
                                        (before code-point-listp)
                                        (after code-point-listp)
                                        (lines language-special-casing-listp)
                                        (ver versionp))
  :returns (casing? special-casing-option-p)
  :short "The mappings of the first line of a list
          that is for a code point and a language
          and whose conditions are true of a character in a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The result is @('nil') if the list has no such line."))
  (b* (((when (endp lines)) nil)
       ((language-special-casing line) (car lines))
       ((when (and (equal line.code-point (code-point-fix cp))
                   (equal line.language (casing-language-fix language))
                   (casing-conditions-hold-p line.conditions
                                             before
                                             after
                                             ver)))
        line.casing))
    (language-special-casing-lookup cp language before after
                                    (cdr lines) ver))
  :hooks nil

  ///

  (fty::deffixequiv language-special-casing-lookup
    :hints (("Goal"
             :induct (language-special-casing-lookup
                      cp language before after lines ver)
             :expand ((:free (cp language before after ver)
                       (language-special-casing-lookup
                        cp language before after lines ver))
                      (:free (cp language before after ver)
                       (language-special-casing-lookup
                        cp language before after
                        (language-special-casing-list-fix lines)
                        ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define language-special-casing-in-context ((cp code-point-p)
                                            (language casing-language-p)
                                            (before code-point-listp)
                                            (after code-point-listp)
                                            (ver versionp))
  :returns (casing? special-casing-option-p)
  :short "The mappings of the line of @('SpecialCasing.txt')
          for a code point and a language
          whose conditions are true of a character in a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The result is @('nil') if the file has no such line.
     The file has at most one line for a code point and a language
     (see @(see tailored-case-conversion-theorems))."))
  (language-special-casing-lookup cp language before after
                                  (language-special-casings ver) ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lowercase-mapping-for-language ((cp code-point-p)
                                        (before code-point-listp)
                                        (after code-point-listp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (mapping code-point-listp)
  :short "The lowercase mapping of a character in a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The mapping is the lowercase mapping of the line
     of @('SpecialCasing.txt') for the code point and the language
     whose conditions are true, if there is one,
     and otherwise the mapping of the default conversion
     (see @(tsee lowercase-mapping-in-context)).
     The mapping can be empty:
     in Turkish, U+0307 COMBINING DOT ABOVE
     after the capital letter I is removed."))
  (b* ((casing? (language-special-casing-in-context
                 cp language before after ver))
       ((when casing?) (special-casing->lower casing?)))
    (lowercase-mapping-in-context cp before after ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define uppercase-mapping-for-language ((cp code-point-p)
                                        (before code-point-listp)
                                        (after code-point-listp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (mapping code-point-listp)
  :short "The uppercase mapping of a character in a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The mapping is the uppercase mapping of the line
     of @('SpecialCasing.txt') for the code point and the language
     whose conditions are true, if there is one,
     and otherwise the @('Uppercase_Mapping') of the code point.
     The mapping can be empty:
     in Lithuanian, U+0307 COMBINING DOT ABOVE
     after a letter with a soft dot is removed."))
  (b* ((casing? (language-special-casing-in-context
                 cp language before after ver))
       ((when casing?) (special-casing->upper casing?)))
    (uppercase-mapping cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define titlecase-mapping-for-language ((cp code-point-p)
                                        (before code-point-listp)
                                        (after code-point-listp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (mapping code-point-listp)
  :short "The titlecase mapping of a character in a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The mapping is the titlecase mapping of the line
     of @('SpecialCasing.txt') for the code point and the language
     whose conditions are true, if there is one,
     and otherwise the @('Titlecase_Mapping') of the code point."))
  (b* ((casing? (language-special-casing-in-context
                 cp language before after ver))
       ((when casing?) (special-casing->title casing?)))
    (titlecase-mapping cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-uppercase-for-language-from ((before code-point-listp)
                                        (cps code-point-listp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toUppercase(X) of the rest of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the characters that are left to convert,
     and the list @('before') the characters of the string before them,
     the nearest first;
     these are part of the context of the characters,
     and are not converted.
     See @(tsee to-uppercase-for-language)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (uppercase-mapping-for-language cp before (cdr cps) language ver)
            (to-uppercase-for-language-from
             (cons cp (code-point-list-fix before))
             (cdr cps)
             language
             ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-uppercase-for-language-from
    :hints (("Goal"
             :induct (to-uppercase-for-language-from before cps language ver)
             :expand ((to-uppercase-for-language-from before cps language ver)
                      (to-uppercase-for-language-from
                       before (code-point-list-fix cps) language ver)
                      (to-uppercase-for-language-from
                       before cps (casing-language-fix language) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define to-uppercase-for-language ((cps code-point-listp)
                                   (language casing-language-p)
                                   (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toUppercase(X) of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its uppercase mapping for the language,
     in its context in the string
     (see @(tsee uppercase-mapping-for-language)):
     this is the rule R1 of [Unicode, Section 3.13.2]
     with the mappings of the language."))
  (to-uppercase-for-language-from nil cps language ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define to-lowercase-for-language-from ((before code-point-listp)
                                        (cps code-point-listp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toLowercase(X) of the rest of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the characters that are left to convert,
     and the list @('before') the characters of the string before them,
     the nearest first;
     these are part of the context of the characters,
     and are not converted.
     See @(tsee to-lowercase-for-language)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (lowercase-mapping-for-language cp before (cdr cps) language ver)
            (to-lowercase-for-language-from
             (cons cp (code-point-list-fix before))
             (cdr cps)
             language
             ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-lowercase-for-language-from
    :hints (("Goal"
             :induct (to-lowercase-for-language-from before cps language ver)
             :expand ((to-lowercase-for-language-from before cps language ver)
                      (to-lowercase-for-language-from
                       before (code-point-list-fix cps) language ver)
                      (to-lowercase-for-language-from
                       before cps (casing-language-fix language) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define to-lowercase-for-language ((cps code-point-listp)
                                   (language casing-language-p)
                                   (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toLowercase(X) of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its lowercase mapping for the language,
     in its context in the string
     (see @(tsee lowercase-mapping-for-language)):
     this is the rule R2 of [Unicode, Section 3.13.2]
     with the mappings of the language."))
  (to-lowercase-for-language-from nil cps language ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase-for-language-from ((before code-point-listp)
                                        (cps code-point-listp)
                                        (titled booleanp)
                                        (language casing-language-p)
                                        (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toTitlecase(X) of the rest of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The arguments @('before'), @('cps') and @('titled')
     are those of @(tsee to-titlecase-from).
     See @(tsee to-titlecase-for-language)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (titled (and titled
                    (not (word-boundary-p before cps ver))))
       (new-before (cons cp (code-point-list-fix before))))
    (cond (titled
           (append (lowercase-mapping-for-language
                    cp before (cdr cps) language ver)
                   (to-titlecase-for-language-from
                    new-before (cdr cps) t language ver)))
          ((cased-p cp ver)
           (append (titlecase-mapping-for-language
                    cp before (cdr cps) language ver)
                   (to-titlecase-for-language-from
                    new-before (cdr cps) t language ver)))
          (t (cons cp (to-titlecase-for-language-from
                       new-before (cdr cps) nil language ver)))))
  :measure (acl2-count cps)
  :hooks nil

  ///

  (fty::deffixequiv to-titlecase-for-language-from
    :args (before cps language ver)
    :hints (("Goal"
             :induct (to-titlecase-for-language-from
                      before cps titled language ver)
             :expand ((to-titlecase-for-language-from
                       before cps titled language ver)
                      (to-titlecase-for-language-from
                       (code-point-list-fix before) cps titled language ver)
                      (to-titlecase-for-language-from
                       before (code-point-list-fix cps) titled language ver)
                      (to-titlecase-for-language-from
                       before cps titled (casing-language-fix language) ver)
                      (to-titlecase-for-language-from
                       before cps titled language (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase-for-language ((cps code-point-listp)
                                   (language casing-language-p)
                                   (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The case conversion toTitlecase(X) of a string,
          tailored for a language, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the rule R3 of [Unicode, Section 3.13.2]
     with the mappings of the language
     (see @(tsee to-titlecase) for the rule):
     the first cased character F after each word boundary
     is mapped to its titlecase mapping for the language
     (see @(tsee titlecase-mapping-for-language)),
     and the characters after F up to the next boundary
     to their lowercase mappings for the language
     (see @(tsee lowercase-mapping-for-language)),
     each in its context in the string.
     The word boundaries are the default ones
     (see @(see word-boundaries)).")
   (xdoc::p
    "Only F gets a titlecase mapping, and F is cased.
     So the titlecase mappings of the lines
     for U+0307 COMBINING DOT ABOVE, which is not cased, are not used:
     see @(see tailored-case-conversion-examples).")
   (xdoc::p
    "In Turkish and Azerbaijani, the lowercase mapping
     of U+0307 COMBINING DOT ABOVE after a capital I is empty.
     So a word that starts with U+0049 LATIN CAPITAL LETTER I and U+0307
     loses the dot, and starts with the capital I without a dot,
     while the same word written with
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     which is canonically equivalent, keeps its first letter.
     The titlecase of a segment of [ICU4X]
     keeps the dot after a capital I that starts the segment:
     see @(see icu-case-conversions)."))
  (to-titlecase-for-language-from nil cps nil language ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define language-special-casing-list-code-points
  ((lines language-special-casing-listp)
   (language casing-language-p))
  :returns (cps code-point-listp)
  :short "The code points of the lines of a list that are for a language."
  (b* (((when (endp lines)) nil)
       ((language-special-casing line) (car lines))
       (cps (language-special-casing-list-code-points (cdr lines) language)))
    (if (equal line.language (casing-language-fix language))
        (cons line.code-point cps)
      cps))
  :hooks nil

  ///

  (fty::deffixequiv language-special-casing-list-code-points
    :hints (("Goal"
             :induct (language-special-casing-list-code-points lines language)
             :expand ((:free (language)
                       (language-special-casing-list-code-points
                        lines language))
                      (:free (language)
                       (language-special-casing-list-code-points
                        (language-special-casing-list-fix lines)
                        language)))))))

;;;;;;;;;;;;;;;;;;;;

(define tailored-code-points ((language casing-language-p) (ver versionp))
  :returns (cps code-point-listp)
  :short "The code points whose case mappings are tailored for a language,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the code points that have a line of @('SpecialCasing.txt')
     with the language, in the order of the file.
     See @(see tailored-case-conversion-theorems) for their values."))
  (language-special-casing-list-code-points (language-special-casings ver)
                                            language)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection tailored-case-conversion-theorems
  :short "Theorems about the case conversions tailored for a language."
  :long
  (xdoc::topstring
   (xdoc::p
    "The mappings of seven code points are tailored for Lithuanian:
     U+0307 COMBINING DOT ABOVE,
     U+0049 LATIN CAPITAL LETTER I,
     U+004A LATIN CAPITAL LETTER J,
     U+012E LATIN CAPITAL LETTER I WITH OGONEK,
     U+00CC LATIN CAPITAL LETTER I WITH GRAVE,
     U+00CD LATIN CAPITAL LETTER I WITH ACUTE and
     U+0128 LATIN CAPITAL LETTER I WITH TILDE.
     The mappings of four are tailored for Turkish,
     and the same four for Azerbaijani:
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     U+0307, U+0049 and U+0069 LATIN SMALL LETTER I.
     A code point has at most one line for a language.")
   (xdoc::p
    "A character that is not one of these
     has the mappings of the default conversions,
     whatever its context.
     So a string without them is converted as by default:
     the tailored conversions are equal to
     @(tsee to-lowercase), @(tsee to-uppercase) and @(tsee to-titlecase).")
   (xdoc::p
    "The conversions for Azerbaijani are those for Turkish:
     the lines for the two languages are the same.")
   (xdoc::p
    "U+0307 is not cased.
     So @(tsee to-titlecase-for-language) does not ask
     for its titlecase mapping,
     which is only that of the first cased character of a word."))

  (defrulel tailored-code-points-values-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (tailored-code-points (casing-language-lithuanian) ver)
                  '(#x0307 #x0049 #x004A #x012E #x00CC #x00CD #x0128))
           (equal (tailored-code-points (casing-language-turkish) ver)
                  '(#x0130 #x0307 #x0049 #x0069))
           (equal (tailored-code-points (casing-language-azerbaijani) ver)
                  '(#x0130 #x0307 #x0049 #x0069))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule tailored-code-points-values
    (and (equal (tailored-code-points (casing-language-lithuanian) ver)
                '(#x0307 #x0049 #x004A #x012E #x00CC #x00CD #x0128))
         (equal (tailored-code-points (casing-language-turkish) ver)
                '(#x0130 #x0307 #x0049 #x0069))
         (equal (tailored-code-points (casing-language-azerbaijani) ver)
                '(#x0130 #x0307 #x0049 #x0069)))
    :use tailored-code-points-values-at-version-fix)

  (defrulel casing-language-fix-possibilities
    (or (equal (casing-language-fix language)
               (casing-language-lithuanian))
        (equal (casing-language-fix language)
               (casing-language-turkish))
        (equal (casing-language-fix language)
               (casing-language-azerbaijani)))
    :rule-classes nil
    :enable casing-language-fix)

  (defrulel tailored-code-points-cases-when-casing-language-p
    (implies (casing-language-p language)
             (b* ((cps (tailored-code-points language ver)))
               (or (equal cps
                          '(#x0307 #x0049 #x004A #x012E #x00CC #x00CD #x0128))
                   (equal cps '(#x0130 #x0307 #x0049 #x0069)))))
    :rule-classes nil
    :disable tailored-code-points-values
    :use (casing-language-fix-possibilities
          tailored-code-points-values))

  (defrulel tailored-code-points-cases
    (b* ((cps (tailored-code-points language ver)))
      (or (equal cps '(#x0307 #x0049 #x004A #x012E #x00CC #x00CD #x0128))
          (equal cps '(#x0130 #x0307 #x0049 #x0069))))
    :rule-classes nil
    :use (:instance tailored-code-points-cases-when-casing-language-p
                    (language (casing-language-fix language))))

  (defrule no-duplicatesp-equal-of-tailored-code-points
    (no-duplicatesp-equal (tailored-code-points language ver))
    :use tailored-code-points-cases)

  (defrulel not-member-equal-of-0-and-tailored-code-points
    (not (member-equal 0 (tailored-code-points language ver)))
    :use tailored-code-points-cases)

  ;; A code point that is not tailored has the default mappings.

  (defrulel language-special-casing-lookup-when-not-member-equal
    (implies (not (member-equal
                   (code-point-fix cp)
                   (language-special-casing-list-code-points lines language)))
             (equal (language-special-casing-lookup
                     cp language before after lines ver)
                    nil))
    :induct (language-special-casing-lookup
             cp language before after lines ver)
    :enable (language-special-casing-lookup
             language-special-casing-list-code-points))

  (defrule language-special-casing-in-context-when-not-tailored
    (implies (not (member-equal (code-point-fix cp)
                                (tailored-code-points language ver)))
             (equal (language-special-casing-in-context
                     cp language before after ver)
                    nil))
    :enable (language-special-casing-in-context
             tailored-code-points))

  (defrule lowercase-mapping-for-language-when-not-tailored
    (implies (not (member-equal (code-point-fix cp)
                                (tailored-code-points language ver)))
             (equal (lowercase-mapping-for-language
                     cp before after language ver)
                    (lowercase-mapping-in-context cp before after ver)))
    :enable lowercase-mapping-for-language)

  (defrule uppercase-mapping-for-language-when-not-tailored
    (implies (not (member-equal (code-point-fix cp)
                                (tailored-code-points language ver)))
             (equal (uppercase-mapping-for-language
                     cp before after language ver)
                    (uppercase-mapping cp ver)))
    :enable uppercase-mapping-for-language)

  (defrule titlecase-mapping-for-language-when-not-tailored
    (implies (not (member-equal (code-point-fix cp)
                                (tailored-code-points language ver)))
             (equal (titlecase-mapping-for-language
                     cp before after language ver)
                    (titlecase-mapping cp ver)))
    :enable titlecase-mapping-for-language)

  ;; A string without tailored code points is converted as by default.

  (defrulel code-point-fix-of-car-when-not-tailored
    (implies (and (consp cps)
                  (not (intersectp-equal
                        cps (tailored-code-points language ver))))
             (not (member-equal (code-point-fix (car cps))
                                (tailored-code-points language ver))))
    :enable (code-point-fix
             intersectp-equal))

  (defrulel not-intersectp-equal-of-cdr-when-not-tailored
    (implies (and (consp cps)
                  (not (intersectp-equal
                        cps (tailored-code-points language ver))))
             (not (intersectp-equal
                   (cdr cps) (tailored-code-points language ver))))
    :enable intersectp-equal)

  (defrulel to-uppercase-for-language-from-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-uppercase-for-language-from before cps language ver)
                    (to-uppercase cps ver)))
    :induct (to-uppercase-for-language-from before cps language ver)
    :enable (to-uppercase-for-language-from
             to-uppercase))

  (defrule to-uppercase-for-language-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-uppercase-for-language cps language ver)
                    (to-uppercase cps ver)))
    :enable to-uppercase-for-language)

  (defrulel to-lowercase-for-language-from-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-lowercase-for-language-from before cps language ver)
                    (to-lowercase-from before cps ver)))
    :induct (to-lowercase-for-language-from before cps language ver)
    :enable (to-lowercase-for-language-from
             to-lowercase-from))

  (defrule to-lowercase-for-language-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-lowercase-for-language cps language ver)
                    (to-lowercase cps ver)))
    :enable (to-lowercase-for-language
             to-lowercase))

  (defrulel to-titlecase-for-language-from-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-titlecase-for-language-from
                     before cps titled language ver)
                    (to-titlecase-from before cps titled ver)))
    :induct (to-titlecase-for-language-from before cps titled language ver)
    :enable (to-titlecase-for-language-from
             to-titlecase-from))

  (defrule to-titlecase-for-language-when-not-tailored
    (implies (not (intersectp-equal cps
                                    (tailored-code-points language ver)))
             (equal (to-titlecase-for-language cps language ver)
                    (to-titlecase cps ver)))
    :enable (to-titlecase-for-language
             to-titlecase))

  ;; The conversions for Azerbaijani are those for Turkish.

  (defrulel language-special-casing-in-context-when-azerbaijani-at-version-fix
    (implies (casing-language-case language :azerbaijani)
             (b* ((ver (version-fix ver)))
               (equal (language-special-casing-in-context
                       cp language before after ver)
                      (language-special-casing-in-context
                       cp (casing-language-turkish) before after ver))))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             language-special-casing-in-context
             language-special-casings
             language-special-casing-lookup))

  (defrule language-special-casing-in-context-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (language-special-casing-in-context
                     cp language before after ver)
                    (language-special-casing-in-context
                     cp (casing-language-turkish) before after ver)))
    :use language-special-casing-in-context-when-azerbaijani-at-version-fix)

  (defrulel to-uppercase-for-language-from-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-uppercase-for-language-from before cps language ver)
                    (to-uppercase-for-language-from
                     before cps (casing-language-turkish) ver)))
    :induct (to-uppercase-for-language-from before cps language ver)
    :enable (to-uppercase-for-language-from
             uppercase-mapping-for-language))

  (defrule to-uppercase-for-language-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-uppercase-for-language cps language ver)
                    (to-uppercase-for-language
                     cps (casing-language-turkish) ver)))
    :enable to-uppercase-for-language)

  (defrulel to-lowercase-for-language-from-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-lowercase-for-language-from before cps language ver)
                    (to-lowercase-for-language-from
                     before cps (casing-language-turkish) ver)))
    :induct (to-lowercase-for-language-from before cps language ver)
    :enable (to-lowercase-for-language-from
             lowercase-mapping-for-language))

  (defrule to-lowercase-for-language-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-lowercase-for-language cps language ver)
                    (to-lowercase-for-language
                     cps (casing-language-turkish) ver)))
    :enable to-lowercase-for-language)

  (defrulel to-titlecase-for-language-from-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-titlecase-for-language-from
                     before cps titled language ver)
                    (to-titlecase-for-language-from
                     before cps titled (casing-language-turkish) ver)))
    :induct (to-titlecase-for-language-from before cps titled language ver)
    :enable (to-titlecase-for-language-from
             lowercase-mapping-for-language
             titlecase-mapping-for-language))

  (defrule to-titlecase-for-language-when-azerbaijani
    (implies (casing-language-case language :azerbaijani)
             (equal (to-titlecase-for-language cps language ver)
                    (to-titlecase-for-language
                     cps (casing-language-turkish) ver)))
    :enable to-titlecase-for-language)

  ;; U+0307 is not cased.

  (defrule not-cased-p-of-u+0307
    (not (cased-p #x0307 ver))
    :enable (cased-p
             cased-ranges)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection tailored-case-conversion-examples
  :short "Examples of the case conversions tailored for a language."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.")
   (xdoc::p
    "In Turkish, the word TITLE is lowercased to
     the letter t, U+0131 LATIN SMALL LETTER DOTLESS I,
     and the letters t, l and e,
     and the word title is uppercased to
     the letter T, U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     and the letters T, L and E.
     The word istanbul is titlecased to U+0130
     and the letters s, t, a, n, b, u and l.
     The default conversions give title, TITLE and Istanbul.")
   (xdoc::p
    "In Turkish, U+0130 is lowercased to
     the letter i, U+0069,
     and so is its canonical decomposition,
     U+0049 LATIN CAPITAL LETTER I and U+0307 COMBINING DOT ABOVE:
     the capital I is before a dot and is lowercased as by default,
     and the dot, which is after a capital I, is removed.
     The dot is also removed
     when U+0323 COMBINING DOT BELOW is between the two.
     When U+0301 COMBINING ACUTE ACCENT is between the two,
     the capital I is not before a dot:
     it is lowercased to U+0131, and the dot is kept.
     The default conversion lowercases U+0130
     to U+0069 and U+0307.")
   (xdoc::p
    "In Lithuanian, U+00CC LATIN CAPITAL LETTER I WITH GRAVE
     is lowercased to U+0069, U+0307 and U+0300 COMBINING GRAVE ACCENT,
     and so is its canonical decomposition, U+0049 and U+0300:
     the capital I has an accent above,
     and its lowercase gets the dot.
     A capital I without an accent above is lowercased to U+0069.")
   (xdoc::p
    "In Lithuanian, the letter i and U+0307 are uppercased
     to the capital I:
     the dot is after a letter with a soft dot and is removed.
     So U+0069, U+0307 and U+0301
     are uppercased to U+0049 and U+0301.
     They are titlecased to U+0049, U+0307 and U+0301:
     the dot is after the first cased character of the word
     and gets its lowercase mapping, which keeps it.
     The line of @('SpecialCasing.txt') for the dot
     has an empty titlecase mapping,
     and the conversion does not use it
     (see @(see tailored-case-conversion-theorems))."))

  (defrulel turkish-case-conversion-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (turkish (casing-language-turkish)))
      (and (equal (to-lowercase-for-language
                   '(#x0054 #x0049 #x0054 #x004C #x0045) turkish ver)
                  '(#x0074 #x0131 #x0074 #x006C #x0065))
           (equal (to-uppercase-for-language
                   '(#x0074 #x0069 #x0074 #x006C #x0065) turkish ver)
                  '(#x0054 #x0130 #x0054 #x004C #x0045))
           (equal (to-titlecase-for-language
                   '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
                   turkish ver)
                  '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                  '(#x0074 #x0069 #x0074 #x006C #x0065))
           (equal (to-uppercase '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                  '(#x0054 #x0049 #x0054 #x004C #x0045))
           (equal (to-titlecase
                   '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
                   ver)
                  '(#x0049 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkish-case-conversion-examples
    (b* ((turkish (casing-language-turkish)))
      (and (equal (to-lowercase-for-language
                   '(#x0054 #x0049 #x0054 #x004C #x0045) turkish ver)
                  '(#x0074 #x0131 #x0074 #x006C #x0065))
           (equal (to-uppercase-for-language
                   '(#x0074 #x0069 #x0074 #x006C #x0065) turkish ver)
                  '(#x0054 #x0130 #x0054 #x004C #x0045))
           (equal (to-titlecase-for-language
                   '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
                   turkish ver)
                  '(#x0130 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))
           (equal (to-lowercase '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                  '(#x0074 #x0069 #x0074 #x006C #x0065))
           (equal (to-uppercase '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                  '(#x0054 #x0049 #x0054 #x004C #x0045))
           (equal (to-titlecase
                   '(#x0069 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C)
                   ver)
                  '(#x0049 #x0073 #x0074 #x0061 #x006E #x0062 #x0075 #x006C))))
    :rule-classes nil
    :use turkish-case-conversion-examples-at-version-fix)

  (defrulel turkish-dot-above-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (turkish (casing-language-turkish)))
      (and (equal (to-lowercase-for-language '(#x0130) turkish ver)
                  '(#x0069))
           (equal (to-lowercase-for-language '(#x0049 #x0307) turkish ver)
                  '(#x0069))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0323 #x0307) turkish ver)
                  '(#x0069 #x0323))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0301 #x0307) turkish ver)
                  '(#x0131 #x0301 #x0307))
           (equal (to-lowercase '(#x0130) ver)
                  '(#x0069 #x0307))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkish-dot-above-examples
    (b* ((turkish (casing-language-turkish)))
      (and (equal (to-lowercase-for-language '(#x0130) turkish ver)
                  '(#x0069))
           (equal (to-lowercase-for-language '(#x0049 #x0307) turkish ver)
                  '(#x0069))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0323 #x0307) turkish ver)
                  '(#x0069 #x0323))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0301 #x0307) turkish ver)
                  '(#x0131 #x0301 #x0307))
           (equal (to-lowercase '(#x0130) ver)
                  '(#x0069 #x0307))))
    :rule-classes nil
    :use turkish-dot-above-examples-at-version-fix)

  (defrulel lithuanian-case-conversion-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (lithuanian (casing-language-lithuanian)))
      (and (equal (to-lowercase-for-language '(#x00CC) lithuanian ver)
                  '(#x0069 #x0307 #x0300))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0300) lithuanian ver)
                  '(#x0069 #x0307 #x0300))
           (equal (to-lowercase-for-language '(#x0049) lithuanian ver)
                  '(#x0069))
           (equal (to-uppercase-for-language
                   '(#x0069 #x0307) lithuanian ver)
                  '(#x0049))
           (equal (to-uppercase-for-language
                   '(#x0069 #x0307 #x0301) lithuanian ver)
                  '(#x0049 #x0301))
           (equal (to-titlecase-for-language
                   '(#x0069 #x0307 #x0301) lithuanian ver)
                  '(#x0049 #x0307 #x0301))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule lithuanian-case-conversion-examples
    (b* ((lithuanian (casing-language-lithuanian)))
      (and (equal (to-lowercase-for-language '(#x00CC) lithuanian ver)
                  '(#x0069 #x0307 #x0300))
           (equal (to-lowercase-for-language
                   '(#x0049 #x0300) lithuanian ver)
                  '(#x0069 #x0307 #x0300))
           (equal (to-lowercase-for-language '(#x0049) lithuanian ver)
                  '(#x0069))
           (equal (to-uppercase-for-language
                   '(#x0069 #x0307) lithuanian ver)
                  '(#x0049))
           (equal (to-uppercase-for-language
                   '(#x0069 #x0307 #x0301) lithuanian ver)
                  '(#x0049 #x0301))
           (equal (to-titlecase-for-language
                   '(#x0069 #x0307 #x0301) lithuanian ver)
                  '(#x0049 #x0307 #x0301))))
    :rule-classes nil
    :use lithuanian-case-conversion-examples-at-version-fix))
