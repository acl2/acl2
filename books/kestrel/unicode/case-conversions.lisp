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
(include-book "maps")
(include-book "cased")
(include-book "case-ignorable")
(include-book "case-mappings")
(include-book "word-boundaries")

(include-book "data/v16.0.0/case-mappings")
(include-book "data/v17.0.0/case-mappings")
(include-book "data/v18.0.0/case-mappings")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-conversions
  :parents (unicode)
  :short "The default case conversions of strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard specifies three default case conversions
     of a string X: toUppercase(X), toLowercase(X) and toTitlecase(X)
     [Unicode, Section 3.13.2, R1, R2 and R3].
     The first two map each character of X
     to its full uppercase or lowercase mapping
     (see @(see case-mappings)),
     and use the mappings that depend on the context of a character
     [Unicode, Section 3.13.1, D138 and Table 3-17].
     The third one finds the word boundaries of X
     [UAX #29, Section 4.1] (see @(see word-boundaries)),
     and maps the first cased character of each word
     to its titlecase mapping:
     see @(tsee to-titlecase),
     and @(tsee to-titlecase-word) for a string that is one word.")
   (xdoc::p
    "The mappings that depend on the context
     are the lines of @('SpecialCasing.txt')
     whose conditions are casing contexts and no language.
     In the supported versions there is one such line,
     for U+03A3 GREEK CAPITAL LETTER SIGMA,
     whose condition is the casing context @('Final_Sigma'):
     U+03A3 is lowercased to U+03C2 GREEK SMALL LETTER FINAL SIGMA
     at the end of a word,
     and otherwise to U+03C3 GREEK SMALL LETTER SIGMA.
     The tool that generates the tables
     stops if a line has other conditions and no language.
     The uppercase and titlecase mappings of the lines for @('Final_Sigma')
     are the full case mappings
     (see @(see final-sigma-casing-theorems)),
     so the context matters only for the lowercase mappings.
     The lines with a language, and their four casing contexts,
     are in @(see tailored-case-conversions)
     and @(see casing-contexts).")
   (xdoc::p
    "The context @('Final_Sigma') holds for a character C
     when C is preceded by a cased character
     and then zero or more case-ignorable characters,
     and C is not followed by zero or more case-ignorable characters
     and then a cased character
     (see @(see cased) and @(see case-ignorable)).
     The context is in the string that is converted,
     not in the result of the conversion,
     as the file @('SpecialCasing.txt') says."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define final-sigma-special-casings ((ver versionp))
  :returns (map special-casing-mapp)
  :short "The map from code points to the mappings
          of the lines of @('SpecialCasing.txt')
          whose condition is @('Final_Sigma'),
          in a version of Unicode."
  (version-case ver
                :v16.0.0 *final-sigma-special-casing-v16.0.0*
                :v17.0.0 *final-sigma-special-casing-v17.0.0*
                :v18.0.0 *final-sigma-special-casing-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define final-sigma-before-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check the condition before a character
          of the casing context @('Final_Sigma'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first.
     The condition is the regular expression
     @('\\p{cased} (\\p{Case_Ignorable})*') before the character,
     whose @('*') consumes as many characters as it can
     [Unicode, Section 3.13.1, Table 3-17].
     So we go back past the case-ignorable characters,
     and check that the character there is cased.
     A character that is both cased and case-ignorable,
     such as U+0345 COMBINING GREEK YPOGEGRAMMENI,
     is gone past."))
  (b* (((when (endp before)) nil)
       (cp (car before))
       ((when (case-ignorable-p cp ver))
        (final-sigma-before-p (cdr before) ver)))
    (cased-p cp ver))
  :hooks nil

  ///

  (fty::deffixequiv final-sigma-before-p
    :hints (("Goal"
             :induct (final-sigma-before-p before ver)
             :expand ((final-sigma-before-p before ver)
                      (final-sigma-before-p (code-point-list-fix before)
                                            ver))))))

;;;;;;;;;;;;;;;;;;;;

(define final-sigma-after-p ((after code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check the condition after a character
          of the casing context @('Final_Sigma'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('after') has the characters after the character.
     The condition is that the regular expression
     @('(\\p{Case_Ignorable})* \\p{cased}')
     does not match after the character;
     its @('*') consumes as many characters as it can
     [Unicode, Section 3.13.1, Table 3-17].
     So we go forward past the case-ignorable characters,
     and check that there is no character there or that it is not cased."))
  (b* (((when (endp after)) t)
       (cp (car after))
       ((when (case-ignorable-p cp ver))
        (final-sigma-after-p (cdr after) ver)))
    (not (cased-p cp ver)))
  :hooks nil

  ///

  (fty::deffixequiv final-sigma-after-p
    :hints (("Goal"
             :induct (final-sigma-after-p after ver)
             :expand ((final-sigma-after-p after ver)
                      (final-sigma-after-p (code-point-list-fix after) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define final-sigma-p ((before code-point-listp)
                       (after code-point-listp)
                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in the casing context @('Final_Sigma'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it."))
  (and (final-sigma-before-p before ver)
       (final-sigma-after-p after ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define lowercase-mapping-in-context ((cp code-point-p)
                                      (before code-point-listp)
                                      (after code-point-listp)
                                      (ver versionp))
  :returns (mapping code-point-listp)
  :short "The lowercase mapping of a character in a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it.
     The mapping is the lowercase mapping
     of the line of @('SpecialCasing.txt') for @('Final_Sigma')
     if the code point has one and is in that context,
     and otherwise the @('Lowercase_Mapping') of the code point."))
  (b* ((casing? (special-casing-map-lookup cp
                                           (final-sigma-special-casings ver)))
       ((when (and casing?
                   (final-sigma-p before after ver)))
        (special-casing->lower casing?)))
    (lowercase-mapping cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-uppercase ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toUppercase(X) of a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its @('Uppercase_Mapping')
     [Unicode, Section 3.13.2, R1]
     (see @(see final-sigma-casing-theorems)
     for why the context does not matter)."))
  (if (endp cps)
      nil
    (append (uppercase-mapping (car cps) ver)
            (to-uppercase (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-uppercase
    :hints (("Goal"
             :induct (to-uppercase cps ver)
             :expand ((to-uppercase cps ver)
                      (to-uppercase (code-point-list-fix cps) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define to-lowercase-from ((before code-point-listp)
                           (cps code-point-listp)
                           (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toLowercase(X)
          of the rest of a string, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the characters that are left to convert,
     and the list @('before') the characters of the string before them,
     the nearest first;
     these are part of the context of the characters,
     and are not converted.
     See @(tsee to-lowercase)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps))))
    (append (lowercase-mapping-in-context cp before (cdr cps) ver)
            (to-lowercase-from (cons cp (code-point-list-fix before))
                               (cdr cps)
                               ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-lowercase-from
    :hints (("Goal"
             :induct (to-lowercase-from before cps ver)
             :expand ((to-lowercase-from before cps ver)
                      (to-lowercase-from before
                                         (code-point-list-fix cps)
                                         ver))))))

;;;;;;;;;;;;;;;;;;;;

(define to-lowercase ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toLowercase(X) of a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its @('Lowercase_Mapping'),
     or to the lowercase mapping of the line of @('SpecialCasing.txt')
     for @('Final_Sigma') if it has one and is in that context
     [Unicode, Section 3.13.2, R2]."))
  (to-lowercase-from nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase-word-from ((before code-point-listp)
                                (cps code-point-listp)
                                (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toTitlecase(X)
          of the rest of a string that is one word,
          up to the first cased character,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the characters that are left to convert,
     and the list @('before') the characters of the string before them,
     the nearest first; none of these is cased.
     See @(tsee to-titlecase-word)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (before (cons cp (code-point-list-fix before)))
       ((unless (cased-p cp ver))
        (cons cp (to-titlecase-word-from before (cdr cps) ver))))
    (append (titlecase-mapping cp ver)
            (to-lowercase-from before (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-titlecase-word-from
    :hints (("Goal"
             :induct (to-titlecase-word-from before cps ver)
             :expand ((to-titlecase-word-from before cps ver)
                      (to-titlecase-word-from before
                                              (code-point-list-fix cps)
                                              ver))))))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase-word ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toTitlecase(X) of a string
          that is one word, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conversion toTitlecase(X) finds the word boundaries of X,
     and maps the first cased character F after each boundary
     to its @('Titlecase_Mapping')
     and the characters after F up to the next boundary
     to their @('Lowercase_Mapping')
     [Unicode, Section 3.13.2, R3].
     This function is that conversion
     for a string X whose word boundaries
     are only at its start and at its end:
     the characters before F are not changed,
     F is mapped to its @('Titlecase_Mapping')
     (see @(see final-sigma-casing-theorems)
     for why its context does not matter),
     and the characters after F are converted
     as by @(tsee to-lowercase), in their context in X.
     The function does not check that X is one word.
     On a string that is one word, it is @(tsee to-titlecase):
     see @(see to-titlecase-of-one-word)."))
  (to-titlecase-word-from nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase-from ((before code-point-listp)
                           (cps code-point-listp)
                           (titled booleanp)
                           (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toTitlecase(X)
          of the rest of a string, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('cps') has the characters that are left to convert,
     and the list @('before') the characters of the string before them,
     the nearest first;
     these are part of the context of the characters,
     and are not converted.
     The flag @('titled') says whether there is a cased character
     between the last word boundary before @('cps') and @('cps'):
     the first one, F, has been mapped to its @('Titlecase_Mapping').
     At a word boundary, the flag is reset.
     See @(tsee to-titlecase)."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (titled (and titled
                    (not (word-boundary-p before cps ver))))
       (new-before (cons cp (code-point-list-fix before))))
    (cond (titled
           (append (lowercase-mapping-in-context cp before (cdr cps) ver)
                   (to-titlecase-from new-before (cdr cps) t ver)))
          ((cased-p cp ver)
           (append (titlecase-mapping cp ver)
                   (to-titlecase-from new-before (cdr cps) t ver)))
          (t (cons cp (to-titlecase-from new-before (cdr cps) nil ver)))))
  :measure (acl2-count cps)
  :hooks nil

  ///

  (fty::deffixequiv to-titlecase-from
    :args (before cps ver)
    :hints (("Goal"
             :induct (to-titlecase-from before cps titled ver)
             :expand ((to-titlecase-from before cps titled ver)
                      (to-titlecase-from (code-point-list-fix before)
                                         cps titled ver)
                      (to-titlecase-from before
                                         (code-point-list-fix cps)
                                         titled ver)
                      (to-titlecase-from before cps titled
                                         (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define to-titlecase ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The default case conversion toTitlecase(X) of a string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conversion toTitlecase(X) finds the word boundaries of X
     (see @(see word-boundaries)),
     and maps the first cased character F after each boundary
     to its @('Titlecase_Mapping')
     and the characters after F up to the next boundary
     to their @('Lowercase_Mapping')
     [Unicode, Section 3.13.2, R3].
     The characters between a boundary and F are not changed.
     A word without a cased character is not changed either:
     the first cased character after its start
     is in a later word, which also starts at a boundary.
     F is mapped to its @('Titlecase_Mapping')
     (see @(see final-sigma-casing-theorems)
     for why its context does not matter),
     and the characters after F are converted
     as by @(tsee to-lowercase), in their context in X,
     which can go past the boundaries of their word."))
  (to-titlecase-from nil cps nil ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection to-titlecase-of-one-word
  :short "On a string that is one word,
          @(tsee to-titlecase) is @(tsee to-titlecase-word)."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string is one word when it has no word boundary
     between two of its characters:
     @(tsee words) gives at most one word.
     Then the only boundary that @(tsee to-titlecase) finds
     is at the start of the string."))

  ;; The lemmas write "one word" as (not (cdr (words-from ...))),
  ;; to which ACL2 rewrites (not (consp (cdr (words-from ...)))).

  (defrulel no-boundary-inside-when-one-word
    (implies (and (not (cdr (words-from before cps ver)))
                  (consp (cdr cps)))
             (not (word-boundary-p (cons (car cps) before)
                                   (cdr cps)
                                   ver)))
    :expand ((words-from before cps ver))
    :disable words-from-in-terms-of-word-pieces)

  (defrulel one-word-of-cdr-when-one-word
    (implies (not (cdr (words-from before cps ver)))
             (not (cdr (words-from (cons (car cps) before)
                                   (cdr cps)
                                   ver))))
    :expand ((words-from before cps ver))
    :enable default-cdr
    :disable words-from-in-terms-of-word-pieces)

  (defrulel to-titlecase-from-titled-when-one-word
    (implies (and (not (cdr (words-from before cps ver)))
                  (or (endp cps)
                      (not (word-boundary-p before cps ver))))
             (equal (to-titlecase-from before cps t ver)
                    (to-lowercase-from before cps ver)))
    :induct (to-lowercase-from before cps ver)
    :expand ((to-titlecase-from before cps t ver))
    :enable (to-lowercase-from
             to-titlecase-from)
    :disable words-from-in-terms-of-word-pieces)

  (defrulel to-titlecase-from-not-titled-when-one-word
    (implies (not (cdr (words-from before cps ver)))
             (equal (to-titlecase-from before cps nil ver)
                    (to-titlecase-word-from before cps ver)))
    :induct (to-titlecase-word-from before cps ver)
    :expand ((to-titlecase-from before cps nil ver))
    :enable (to-titlecase-word-from
             to-titlecase-from)
    :disable words-from-in-terms-of-word-pieces)

  (defrule to-titlecase-when-one-word
    (implies (not (consp (cdr (words cps ver))))
             (equal (to-titlecase cps ver)
                    (to-titlecase-word cps ver)))
    :enable (to-titlecase
             to-titlecase-word
             words)
    :disable (words-in-terms-of-word-pieces
              words-from-in-terms-of-word-pieces)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection final-sigma-casing-theorems
  :short "The lines of @('SpecialCasing.txt') for @('Final_Sigma')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Only U+03A3 GREEK CAPITAL LETTER SIGMA has a line for @('Final_Sigma'),
     and the uppercase and titlecase mappings of the line
     are its full uppercase and titlecase mappings.
     So the context does not change the uppercase and titlecase mappings
     of any character,
     and the case conversion toUppercase(X) maps each character
     to its @('Uppercase_Mapping') (see @(tsee to-uppercase)).
     We prove this by checking it on every code point, for each version;
     so adding a version checks it for that version.")
   (xdoc::p
    "The lowercase mapping of U+03A3 is U+03C2 GREEK SMALL LETTER FINAL SIGMA
     in the context @('Final_Sigma'),
     and its @('Lowercase_Mapping'), U+03C3 GREEK SMALL LETTER SIGMA,
     otherwise."))

  (local
   (define u+03a3-only-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (special-casing-map-lookup cp
                                         (final-sigma-special-casings ver)))
         (equal (code-point-fix cp) #x03A3))
     :hooks nil))

  (local
   (std::deflist u+03a3-only-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (u+03a3-only-ok x ver)))

  (local
   (define final-sigma-casing-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((casing? (special-casing-map-lookup
                    cp (final-sigma-special-casings ver))))
       (or (not casing?)
           (and (equal (special-casing->title casing?)
                       (titlecase-mapping cp ver))
                (equal (special-casing->upper casing?)
                       (uppercase-mapping cp ver)))))
     :hooks nil))

  (local
   (std::deflist final-sigma-casing-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (final-sigma-casing-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel u+03a3-only-ok-listp-of-all-code-points
    (u+03a3-only-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable u+03a3-only-ok-listp-of-cons)

  (defrulel final-sigma-casing-ok-listp-of-all-code-points
    (final-sigma-casing-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable final-sigma-casing-ok-listp-of-cons)

  (defrulel u+03a3-only-ok-holds
    (u+03a3-only-ok cp ver)
    :rule-classes nil
    :use (:instance u+03a3-only-ok-when-member-equal-of-u+03a3-only-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable u+03a3-only-ok)

  (defrulel final-sigma-casing-ok-holds
    (final-sigma-casing-ok cp ver)
    :rule-classes nil
    :use (:instance
          final-sigma-casing-ok-when-member-equal-of-final-sigma-casing-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable final-sigma-casing-ok)

  (defrule final-sigma-special-casing-when-not-u+03a3
    (implies (not (equal (code-point-fix cp) #x03A3))
             (not (special-casing-map-lookup
                   cp (final-sigma-special-casings ver))))
    :enable u+03a3-only-ok
    :use u+03a3-only-ok-holds)

  (defrule final-sigma-special-casing-titlecase-and-uppercase
    (b* ((casing? (special-casing-map-lookup
                   cp (final-sigma-special-casings ver))))
      (implies casing?
               (and (equal (special-casing->title casing?)
                           (titlecase-mapping cp ver))
                    (equal (special-casing->upper casing?)
                           (uppercase-mapping cp ver)))))
    :enable final-sigma-casing-ok
    :use final-sigma-casing-ok-holds)

  (defrule lowercase-mapping-in-context-when-not-u+03a3
    (implies (not (equal (code-point-fix cp) #x03A3))
             (equal (lowercase-mapping-in-context cp before after ver)
                    (lowercase-mapping cp ver)))
    :enable lowercase-mapping-in-context)

  (defrule lowercase-mapping-in-context-of-u+03a3
    (equal (lowercase-mapping-in-context #x03A3 before after ver)
           (if (final-sigma-p before after ver)
               '(#x03C2)
             '(#x03C3)))
    :enable (lowercase-mapping-in-context
             final-sigma-special-casings
             lowercase-mapping
             special-casings
             simple-lowercase-mapping
             simple-lowercase-mappings)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-conversion-theorems
  :short "Theorems about the case conversions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The uppercase conversion of a concatenation
     is the concatenation of the uppercase conversions,
     and so is the lowercase conversion
     when the strings do not contain U+03A3 GREEK CAPITAL LETTER SIGMA.
     The conversions of a single character are its full case mappings:
     a single U+03A3 is not in the context @('Final_Sigma'),
     because no cased character precedes it."))

  (defrule to-uppercase-of-append
    (equal (to-uppercase (append cps1 cps2) ver)
           (append (to-uppercase cps1 ver)
                   (to-uppercase cps2 ver)))
    :induct (to-uppercase cps1 ver)
    :enable to-uppercase)

  (defrule to-uppercase-of-list
    (equal (to-uppercase (list cp) ver)
           (uppercase-mapping cp ver))
    :enable to-uppercase)

  (defrule to-lowercase-of-list
    (equal (to-lowercase (list cp) ver)
           (lowercase-mapping cp ver))
    :enable (to-lowercase
             to-lowercase-from
             lowercase-mapping-in-context
             final-sigma-p
             final-sigma-before-p))

  (local
   (define lowercase-mapping-of-each ((cps code-point-listp) (ver versionp))
     :returns (new-cps code-point-listp)
     (if (endp cps)
         nil
       (append (lowercase-mapping (car cps) ver)
               (lowercase-mapping-of-each (cdr cps) ver)))
     :hooks nil))

  (defrulel code-point-fix-of-car-when-no-u+03a3
    (implies (and (consp cps)
                  (not (member-equal #x03A3 cps)))
             (not (equal (code-point-fix (car cps)) #x03A3)))
    :enable code-point-fix)

  (defrulel to-lowercase-from-when-no-u+03a3
    (implies (not (member-equal #x03A3 cps))
             (equal (to-lowercase-from before cps ver)
                    (lowercase-mapping-of-each cps ver)))
    :induct (to-lowercase-from before cps ver)
    :enable (to-lowercase-from
             lowercase-mapping-of-each))

  (defrulel lowercase-mapping-of-each-of-append
    (equal (lowercase-mapping-of-each (append cps1 cps2) ver)
           (append (lowercase-mapping-of-each cps1 ver)
                   (lowercase-mapping-of-each cps2 ver)))
    :induct (lowercase-mapping-of-each cps1 ver)
    :enable lowercase-mapping-of-each)

  (defrule to-lowercase-of-append-when-no-u+03a3
    (implies (and (not (member-equal #x03A3 cps1))
                  (not (member-equal #x03A3 cps2)))
             (equal (to-lowercase (append cps1 cps2) ver)
                    (append (to-lowercase cps1 ver)
                            (to-lowercase cps2 ver))))
    :enable to-lowercase))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-conversion-examples
  :short "Examples of case conversions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.
     The first ones are the examples of the Unicode Standard
     for U+0345 COMBINING GREEK YPOGEGRAMMENI,
     which is both cased and case-ignorable
     [Unicode, Section 3.13.1, Table 3-17]:
     the condition of @('Final_Sigma') before a character
     is not satisfied if the character is preceded only by U+0345,
     and is satisfied if it is preceded by
     U+0391 GREEK CAPITAL LETTER ALPHA and then U+0345;
     the condition after a character
     is satisfied if the character is followed only by U+0345,
     and is not satisfied if it is followed by U+0345 and then U+0391.")
   (xdoc::p
    "In the Greek word written with
     U+039F GREEK CAPITAL LETTER OMICRON,
     U+0394 GREEK CAPITAL LETTER DELTA,
     U+039F and U+03A3 GREEK CAPITAL LETTER SIGMA,
     the sigma ends the word and is lowercased to the final sigma,
     U+03C2.
     Followed by U+0391 it is lowercased to U+03C3;
     after U+0391 and U+0345 it ends the word.")
   (xdoc::p
    "The word written with
     U+0068 LATIN SMALL LETTER H, U+0065 LATIN SMALL LETTER E,
     U+0069 LATIN SMALL LETTER I and U+00DF LATIN SMALL LETTER SHARP S
     is uppercased to the five letters H, E, I, S and S,
     and is titlecased to the capital H followed by
     the other three letters.
     A word that starts with an uncased character,
     such as U+0027 APOSTROPHE,
     is titlecased at its first cased character.")
   (xdoc::p
    "The sample sentence of [UAX #29, Figure 1] in lower case,")
   (xdoc::blockquote
    "the quick (&ldquo;brown&rdquo;) fox can&rsquo;t jump 32.3 feet, right?")
   (xdoc::p
    "is titlecased to")
   (xdoc::blockquote
    "The Quick (&ldquo;Brown&rdquo;) Fox Can&rsquo;t Jump 32.3 Feet, Right?")
   (xdoc::p
    "(see @(see word-boundaries-examples) for its words).
     In the two Greek words written with
     U+039F, U+0394, U+039F and U+03A3,
     separated by a space,
     each sigma ends its word
     and is lowercased to the final sigma.
     In U+0391 U+03A3 U+005E CIRCUMFLEX ACCENT U+0391,
     the circumflex, which is case-ignorable, is a word of its own,
     and so is the last alpha;
     the sigma is lowercased to U+03C3, not to the final sigma,
     because its context goes past the end of its word."))

  (defrule final-sigma-of-u+0345-examples
    (and (not (final-sigma-before-p '(#x0345) ver))
         (final-sigma-before-p '(#x0345 #x0391) ver)
         (final-sigma-after-p '(#x0345) ver)
         (not (final-sigma-after-p '(#x0345 #x0391) ver)))
    :rule-classes nil
    :enable (final-sigma-before-p
             final-sigma-after-p
             cased-p
             cased-ranges
             case-ignorable-p
             case-ignorable-ranges))

  (defrule to-lowercase-of-greek-examples
    (and (equal (to-lowercase '(#x039F #x0394 #x039F #x03A3) ver)
                '(#x03BF #x03B4 #x03BF #x03C2))
         (equal (to-lowercase '(#x039F #x0394 #x039F #x03A3 #x0391) ver)
                '(#x03BF #x03B4 #x03BF #x03C3 #x03B1))
         (equal (to-lowercase '(#x0391 #x0345 #x03A3) ver)
                '(#x03B1 #x0345 #x03C2)))
    :rule-classes nil
    :enable (to-lowercase
             to-lowercase-from
             final-sigma-p
             final-sigma-before-p
             final-sigma-after-p
             cased-p
             cased-ranges
             case-ignorable-p
             case-ignorable-ranges
             lowercase-mapping
             special-casings
             simple-lowercase-mapping
             simple-lowercase-mappings))

  (defrule to-uppercase-and-to-titlecase-word-examples
    (and (equal (to-uppercase '(#x0068 #x0065 #x0069 #x00DF) ver)
                '(#x0048 #x0045 #x0049 #x0053 #x0053))
         (equal (to-titlecase-word '(#x0068 #x0065 #x0069 #x00DF) ver)
                '(#x0048 #x0065 #x0069 #x00DF))
         (equal (to-titlecase-word '(#x0027 #x0074 #x0069 #x0073) ver)
                '(#x0027 #x0054 #x0069 #x0073)))
    :rule-classes nil
    :enable (to-uppercase
             to-titlecase-word
             to-titlecase-word-from
             to-lowercase-from
             cased-p
             cased-ranges
             uppercase-mapping
             titlecase-mapping
             lowercase-mapping
             special-casings
             simple-uppercase-mapping
             simple-uppercase-mappings
             simple-titlecase-mapping
             simple-titlecase-mappings
             simple-lowercase-mapping
             simple-lowercase-mappings))

  (defrulel to-titlecase-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (to-titlecase
                   (list #x0074 #x0068 #x0065 #x0020 #x0071 #x0075 #x0069 #x0063
                         #x006B #x0020 #x0028 #x201C #x0062 #x0072 #x006F #x0077
                         #x006E #x201D #x0029 #x0020 #x0066 #x006F #x0078 #x0020
                         #x0063 #x0061 #x006E #x2019 #x0074 #x0020 #x006A #x0075
                         #x006D #x0070 #x0020 #x0033 #x0032 #x002E #x0033 #x0020
                         #x0066 #x0065 #x0065 #x0074 #x002C #x0020 #x0072 #x0069
                         #x0067 #x0068 #x0074 #x003F)
                   ver)
                  (list #x0054 #x0068 #x0065 #x0020 #x0051 #x0075 #x0069 #x0063
                        #x006B #x0020 #x0028 #x201C #x0042 #x0072 #x006F #x0077
                        #x006E #x201D #x0029 #x0020 #x0046 #x006F #x0078 #x0020
                        #x0043 #x0061 #x006E #x2019 #x0074 #x0020 #x004A #x0075
                        #x006D #x0070 #x0020 #x0033 #x0032 #x002E #x0033 #x0020
                        #x0046 #x0065 #x0065 #x0074 #x002C #x0020 #x0052 #x0069
                        #x0067 #x0068 #x0074 #x003F))
           (equal (to-titlecase (list #x039F #x0394 #x039F #x03A3 #x0020
                                      #x039F #x0394 #x039F #x03A3)
                                ver)
                  (list #x039F #x03B4 #x03BF #x03C2 #x0020
                        #x039F #x03B4 #x03BF #x03C2))
           (equal (to-titlecase (list #x0391 #x03A3 #x005E #x0391) ver)
                  (list #x0391 #x03C3 #x005E #x0391))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule to-titlecase-examples
    (and (equal (to-titlecase
                 (list #x0074 #x0068 #x0065 #x0020 #x0071 #x0075 #x0069 #x0063
                       #x006B #x0020 #x0028 #x201C #x0062 #x0072 #x006F #x0077
                       #x006E #x201D #x0029 #x0020 #x0066 #x006F #x0078 #x0020
                       #x0063 #x0061 #x006E #x2019 #x0074 #x0020 #x006A #x0075
                       #x006D #x0070 #x0020 #x0033 #x0032 #x002E #x0033 #x0020
                       #x0066 #x0065 #x0065 #x0074 #x002C #x0020 #x0072 #x0069
                       #x0067 #x0068 #x0074 #x003F)
                 ver)
                (list #x0054 #x0068 #x0065 #x0020 #x0051 #x0075 #x0069 #x0063
                      #x006B #x0020 #x0028 #x201C #x0042 #x0072 #x006F #x0077
                      #x006E #x201D #x0029 #x0020 #x0046 #x006F #x0078 #x0020
                      #x0043 #x0061 #x006E #x2019 #x0074 #x0020 #x004A #x0075
                      #x006D #x0070 #x0020 #x0033 #x0032 #x002E #x0033 #x0020
                      #x0046 #x0065 #x0065 #x0074 #x002C #x0020 #x0052 #x0069
                      #x0067 #x0068 #x0074 #x003F))
         (equal (to-titlecase (list #x039F #x0394 #x039F #x03A3 #x0020
                                    #x039F #x0394 #x039F #x03A3)
                              ver)
                (list #x039F #x03B4 #x03BF #x03C2 #x0020
                      #x039F #x03B4 #x03BF #x03C2))
         (equal (to-titlecase (list #x0391 #x03A3 #x005E #x0391) ver)
                (list #x0391 #x03C3 #x005E #x0391)))
    :rule-classes nil
    :use to-titlecase-examples-at-version-fix))
