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
(include-book "cased")
(include-book "case-mappings")
(include-book "case-conversions")
(include-book "case-folding")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-conversion-properties
  :parents (case-conversions)
  :short "Properties of the default case conversions:
          they change only cased characters,
          and converting twice to lower case or to upper case
          is converting once."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character is cased when it has the @('Lowercase')
     or the @('Uppercase') property
     or is a titlecase letter [Unicode, Section 3.13.1, D135]
     (see @(see cased)).
     The Unicode Standard defines that
     from the properties of a character, not from its case mappings.
     The theorems in @(see uncased-code-points-unchanged)
     relate the two:
     every case mapping and case folding
     of a code point that is not cased is the code point itself.
     The converse does not hold:
     U+00AA FEMININE ORDINAL INDICATOR is cased
     and has no case mapping other than itself.")
   (xdoc::p
    "The theorems in @(see case-conversion-idempotence) say that
     the lowercase conversion of a string
     is not changed by the lowercase conversion,
     and the same for the uppercase conversion.
     The titlecase conversion can change its own result:
     see @(see to-titlecase-twice-example)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection uncased-code-points-unchanged
  :short "The case mappings and the case foldings
          do not change a code point that is not cased."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a code point that is not cased,
     the @('Lowercase_Mapping'), the @('Uppercase_Mapping'),
     the @('Titlecase_Mapping') and the @('Case_Folding')
     are the code point alone,
     and the three simple case mappings and the @('Simple_Case_Folding')
     are the code point.
     So only the code points that have the @('Lowercase')
     or the @('Uppercase') property,
     and the titlecase letters, have case mappings.")
   (xdoc::p
    "We prove this by checking it on every code point, for each version;
     so adding a version checks it for that version.
     The theorem is disabled by default.")
   (xdoc::p
    "U+00AA FEMININE ORDINAL INDICATOR has the @('Lowercase') property,
     through @('Other_Lowercase'), and so is cased;
     its case mappings and foldings are itself."))

  (local
   (define uncased-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp)))
       (or (cased-p cp ver)
           (and (equal (lowercase-mapping cp ver) (list cp))
                (equal (uppercase-mapping cp ver) (list cp))
                (equal (titlecase-mapping cp ver) (list cp))
                (equal (full-case-folding cp ver) (list cp))
                (equal (simple-lowercase-mapping cp ver) cp)
                (equal (simple-uppercase-mapping cp ver) cp)
                (equal (simple-titlecase-mapping cp ver) cp)
                (equal (simple-case-folding cp ver) cp))))
     :hooks nil))

  (local
   (std::deflist uncased-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (uncased-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel uncased-ok-listp-of-all-code-points
    (uncased-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable uncased-ok-listp-of-cons)

  (defrulel uncased-ok-holds
    (uncased-ok cp ver)
    :rule-classes nil
    :use (:instance uncased-ok-when-member-equal-of-uncased-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable uncased-ok)

  (defruled case-mappings-when-not-cased-p
    (implies (not (cased-p cp ver))
             (and (equal (lowercase-mapping cp ver)
                         (list (code-point-fix cp)))
                  (equal (uppercase-mapping cp ver)
                         (list (code-point-fix cp)))
                  (equal (titlecase-mapping cp ver)
                         (list (code-point-fix cp)))
                  (equal (full-case-folding cp ver)
                         (list (code-point-fix cp)))
                  (equal (simple-lowercase-mapping cp ver)
                         (code-point-fix cp))
                  (equal (simple-uppercase-mapping cp ver)
                         (code-point-fix cp))
                  (equal (simple-titlecase-mapping cp ver)
                         (code-point-fix cp))
                  (equal (simple-case-folding cp ver)
                         (code-point-fix cp))))
    :enable uncased-ok
    :use uncased-ok-holds)

  (defrulel case-mappings-of-u+00aa-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (cased-p #x00AA ver)
           (equal (lowercase-mapping #x00AA ver) '(#x00AA))
           (equal (uppercase-mapping #x00AA ver) '(#x00AA))
           (equal (titlecase-mapping #x00AA ver) '(#x00AA))
           (equal (full-case-folding #x00AA ver) '(#x00AA))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule case-mappings-of-u+00aa-example
    (and (cased-p #x00AA ver)
         (equal (lowercase-mapping #x00AA ver) '(#x00AA))
         (equal (uppercase-mapping #x00AA ver) '(#x00AA))
         (equal (titlecase-mapping #x00AA ver) '(#x00AA))
         (equal (full-case-folding #x00AA ver) '(#x00AA)))
    :rule-classes nil
    :use case-mappings-of-u+00aa-example-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-conversion-idempotence
  :short "Converting a string twice to lower case, or twice to upper case,
          gives what converting it once gives."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every code point of the @('Lowercase_Mapping') of a code point
     is its own @('Lowercase_Mapping'),
     and every code point of the @('Uppercase_Mapping') of a code point
     is its own @('Uppercase_Mapping').
     We prove this by checking it on every code point, for each version;
     so adding a version checks it for that version.")
   (xdoc::p
    "So @(tsee to-uppercase) does not change its result.
     For @(tsee to-lowercase) there is also the casing context:
     only U+03A3 GREEK CAPITAL LETTER SIGMA has a mapping
     that depends on its context,
     and its two lowercase mappings,
     U+03C3 GREEK SMALL LETTER SIGMA
     and U+03C2 GREEK SMALL LETTER FINAL SIGMA,
     are their own @('Lowercase_Mapping').
     So no code point of a lowercase conversion
     has a mapping that depends on its context,
     and @(tsee to-lowercase) does not change its result."))

  (local
   (define lowercase-stable-p ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (lowercase-mapping cp ver)
            (list (code-point-fix cp)))
     :hooks (:fix)))

  (local
   (std::deflist lowercase-stable-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (lowercase-stable-p x ver)
     ///
     (fty::deffixequiv lowercase-stable-listp
       :args ((ver versionp))
       :hints (("Goal"
                :induct (lowercase-stable-listp x ver)
                :in-theory (enable lowercase-stable-listp))))))

  (local
   (define uppercase-stable-p ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (uppercase-mapping cp ver)
            (list (code-point-fix cp)))
     :hooks (:fix)))

  (local
   (std::deflist uppercase-stable-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (uppercase-stable-p x ver)
     ///
     (fty::deffixequiv uppercase-stable-listp
       :args ((ver versionp))
       :hints (("Goal"
                :induct (uppercase-stable-listp x ver)
                :in-theory (enable uppercase-stable-listp))))))

  (local
   (define case-twice-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (and (lowercase-stable-listp (lowercase-mapping cp ver) ver)
          (uppercase-stable-listp (uppercase-mapping cp ver) ver))
     :hooks nil))

  (local
   (std::deflist case-twice-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (case-twice-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel case-twice-ok-listp-of-all-code-points
    (case-twice-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable case-twice-ok-listp-of-cons)

  (defrulel case-twice-ok-holds
    (case-twice-ok cp ver)
    :rule-classes nil
    :use (:instance case-twice-ok-when-member-equal-of-case-twice-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable case-twice-ok)

  ;; Uppercase.

  (defrulel uppercase-stable-listp-of-uppercase-mapping
    (uppercase-stable-listp (uppercase-mapping cp ver) ver)
    :enable case-twice-ok
    :use case-twice-ok-holds)

  (defrulel uppercase-stable-listp-of-to-uppercase
    (uppercase-stable-listp (to-uppercase cps ver) ver)
    :induct (to-uppercase cps ver)
    :enable to-uppercase)

  (defrulel to-uppercase-when-uppercase-stable-listp
    (implies (uppercase-stable-listp cps ver)
             (equal (to-uppercase cps ver)
                    (code-point-list-fix cps)))
    :induct (to-uppercase cps ver)
    :enable (to-uppercase
             uppercase-stable-p
             code-point-list-fix))

  (defrule to-uppercase-of-to-uppercase
    (equal (to-uppercase (to-uppercase cps ver) ver)
           (to-uppercase cps ver)))

  ;; Lowercase.

  (defrulel lowercase-stable-listp-of-lowercase-mapping
    (lowercase-stable-listp (lowercase-mapping cp ver) ver)
    :enable case-twice-ok
    :use case-twice-ok-holds)

  (defrulel lowercase-mappings-of-sigmas
    (and (equal (lowercase-mapping #x03A3 ver) '(#x03C3))
         (equal (lowercase-mapping #x03C2 ver) '(#x03C2))
         (equal (lowercase-mapping #x03C3 ver) '(#x03C3)))
    :enable (lowercase-mapping
             special-casings
             simple-lowercase-mapping
             simple-lowercase-mappings))

  (defrulel lowercase-stable-listp-of-mapping-in-context-when-code-point-p
    (implies (code-point-p cp)
             (lowercase-stable-listp
              (lowercase-mapping-in-context cp before after ver)
              ver))
    :rule-classes nil
    :cases ((equal cp #x03A3))
    :enable lowercase-stable-p)

  (defrulel lowercase-stable-listp-of-lowercase-mapping-in-context
    (lowercase-stable-listp
     (lowercase-mapping-in-context cp before after ver)
     ver)
    :use (:instance
          lowercase-stable-listp-of-mapping-in-context-when-code-point-p
          (cp (code-point-fix cp))))

  (defrulel lowercase-stable-listp-of-to-lowercase-from
    (lowercase-stable-listp (to-lowercase-from before cps ver) ver)
    :induct (to-lowercase-from before cps ver)
    :enable to-lowercase-from)

  (defrulel not-u+03a3-when-lowercase-stable-p-and-code-point-p
    (implies (and (code-point-p cp)
                  (lowercase-stable-p cp ver))
             (not (equal cp #x03A3)))
    :rule-classes nil
    :enable lowercase-stable-p)

  (defrulel not-u+03a3-when-lowercase-stable-p
    (implies (lowercase-stable-p cp ver)
             (not (equal (code-point-fix cp) #x03A3)))
    :use (:instance not-u+03a3-when-lowercase-stable-p-and-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel lowercase-mapping-in-context-when-lowercase-stable-p
    (implies (lowercase-stable-p cp ver)
             (equal (lowercase-mapping-in-context cp before after ver)
                    (list (code-point-fix cp))))
    :enable lowercase-stable-p
    :disable not-u+03a3-when-lowercase-stable-p
    :use not-u+03a3-when-lowercase-stable-p)

  (defrulel to-lowercase-from-when-lowercase-stable-listp
    (implies (lowercase-stable-listp cps ver)
             (equal (to-lowercase-from before cps ver)
                    (code-point-list-fix cps)))
    :induct (to-lowercase-from before cps ver)
    :enable (to-lowercase-from
             code-point-list-fix))

  (defrule to-lowercase-of-to-lowercase
    (equal (to-lowercase (to-lowercase cps ver) ver)
           (to-lowercase cps ver))
    :enable to-lowercase))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection to-titlecase-twice-example
  :short "Converting a string twice to title case
          can give another string than converting it once."
  :long
  (xdoc::topstring
   (xdoc::p
    "The example holds in every supported version.
     The string is U+03A3 GREEK CAPITAL LETTER SIGMA,
     U+002E FULL STOP and U+0345 COMBINING GREEK YPOGEGRAMMENI.
     It has two words: the sigma, and the full stop with the mark
     (see @(see word-boundaries)).
     The mark is cased, and is the first cased character of its word,
     so it is mapped to its @('Titlecase_Mapping'),
     U+0399 GREEK CAPITAL LETTER IOTA.
     The result, the sigma, the full stop and the iota, is one word:
     a full stop between two letters does not end a word.
     So converting it again maps the iota,
     which is no longer the first cased character of a word,
     to its lowercase mapping, U+03B9 GREEK SMALL LETTER IOTA.
     A third conversion changes nothing."))

  (defrulel to-titlecase-twice-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (to-titlecase '(#x03A3 #x002E #x0345) ver)
                  '(#x03A3 #x002E #x0399))
           (equal (to-titlecase '(#x03A3 #x002E #x0399) ver)
                  '(#x03A3 #x002E #x03B9))
           (equal (to-titlecase '(#x03A3 #x002E #x03B9) ver)
                  '(#x03A3 #x002E #x03B9))
           (equal (len (words '(#x03A3 #x002E #x0345) ver)) 2)
           (equal (len (words '(#x03A3 #x002E #x0399) ver)) 1)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule to-titlecase-twice-example
    (and (equal (to-titlecase '(#x03A3 #x002E #x0345) ver)
                '(#x03A3 #x002E #x0399))
         (equal (to-titlecase '(#x03A3 #x002E #x0399) ver)
                '(#x03A3 #x002E #x03B9))
         (equal (to-titlecase '(#x03A3 #x002E #x03B9) ver)
                '(#x03A3 #x002E #x03B9))
         (equal (len (words '(#x03A3 #x002E #x0345) ver)) 2)
         (equal (len (words '(#x03A3 #x002E #x0399) ver)) 1))
    :rule-classes nil
    :use to-titlecase-twice-example-at-version-fix))
