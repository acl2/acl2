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
(include-book "decompositions")
(include-book "normalization")
(include-book "case-conversions")
(include-book "case-folding")
(include-book "case-detection")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ string-case-detection
  :parents (case-detection)
  :short "Default case detection of strings:
          isLowercase, isUppercase, isTitlecase, isCasefolded and isCased."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard defines the casing status of a string X
     with the default case conversions and the default case folding
     (see @(see case-conversions) and @(see case-folding)),
     applied to the Normalization Form D (NFD) Y of X
     [Unicode, Section 3.13.4]:
     X is lowercase when toLowercase(Y) is Y [D139],
     uppercase when toUppercase(Y) is Y [D140],
     titlecase when toTitlecase(Y) is Y [D141],
     and case-folded when toCasefold(Y) is Y [D142].
     X is cased when it is not lowercase, not uppercase or not titlecase
     [D143].
     These are properties of a string as a whole;
     the properties @('Lowercase') and @('Uppercase')
     are properties of code points
     (see @(see lowercase) and @(see uppercase)).")
   (xdoc::p
    "A string can have more than one status.
     A string without letters, such as a digit, is not cased,
     so it is lowercase, uppercase and titlecase.
     See @(see string-case-detection-examples).")
   (xdoc::p
    "The Unicode Standard says that the properties of code points
     whose names begin with @('Changes_When_')
     (see @(see case-detection))
     can be used to implement the detection.
     The theorems in @(see string-case-detection-theorems) say how:
     a string is lowercase when no code point of its NFD
     has @('Changes_When_Lowercased'),
     and the same holds for uppercase and for case-folded;
     a string is cased when some code point of its NFD
     has @('Changes_When_Casemapped')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define lowercase-string-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string is lowercase: isLowercase(X),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string is lowercase when toLowercase
     does not change its Normalization Form D
     [Unicode, Section 3.13.4, D139]."))
  (b* ((nfd (nfd cps ver)))
    (equal (to-lowercase nfd ver) nfd))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define uppercase-string-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string is uppercase: isUppercase(X),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string is uppercase when toUppercase
     does not change its Normalization Form D
     [Unicode, Section 3.13.4, D140]."))
  (b* ((nfd (nfd cps ver)))
    (equal (to-uppercase nfd ver) nfd))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define titlecase-string-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string is titlecase: isTitlecase(X),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string is titlecase when toTitlecase
     does not change its Normalization Form D
     [Unicode, Section 3.13.4, D141]."))
  (b* ((nfd (nfd cps ver)))
    (equal (to-titlecase nfd ver) nfd))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define casefolded-string-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string is case-folded: isCasefolded(X),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string is case-folded when toCasefold
     does not change its Normalization Form D
     [Unicode, Section 3.13.4, D142]."))
  (b* ((nfd (nfd cps ver)))
    (equal (to-casefold nfd ver) nfd))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define cased-string-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a string is cased: isCased(X),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The string is cased when it is not lowercase,
     not uppercase or not titlecase
     [Unicode, Section 3.13.4, D143]."))
  (not (and (lowercase-string-p cps ver)
            (uppercase-string-p cps ver)
            (titlecase-string-p cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::deflist changes-when-lowercased-free-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if no code point of a list has the property
          @('Changes_When_Lowercased'),
          in a version of Unicode."
  (not (changes-when-lowercased-p x ver))

  ///

  (fty::deffixequiv changes-when-lowercased-free-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (changes-when-lowercased-free-p x ver)
             :in-theory (enable changes-when-lowercased-free-p)))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist changes-when-uppercased-free-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if no code point of a list has the property
          @('Changes_When_Uppercased'),
          in a version of Unicode."
  (not (changes-when-uppercased-p x ver))

  ///

  (fty::deffixequiv changes-when-uppercased-free-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (changes-when-uppercased-free-p x ver)
             :in-theory (enable changes-when-uppercased-free-p)))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist changes-when-casefolded-free-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if no code point of a list has the property
          @('Changes_When_Casefolded'),
          in a version of Unicode."
  (not (changes-when-casefolded-p x ver))

  ///

  (fty::deffixequiv changes-when-casefolded-free-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (changes-when-casefolded-free-p x ver)
             :in-theory (enable changes-when-casefolded-free-p)))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist changes-when-casemapped-free-p (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if no code point of a list has the property
          @('Changes_When_Casemapped'),
          in a version of Unicode."
  (not (changes-when-casemapped-p x ver))

  ///

  (fty::deffixequiv changes-when-casemapped-free-p
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (changes-when-casemapped-free-p x ver)
             :in-theory (enable changes-when-casemapped-free-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection string-case-detection-theorems
  :short "Case detection of strings
          with the properties @('Changes_When_Lowercased'),
          @('Changes_When_Uppercased'), @('Changes_When_Casefolded')
          and @('Changes_When_Casemapped')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string is lowercase exactly when no code point
     of its Normalization Form D (NFD)
     has the @('Changes_When_Lowercased') property;
     it is uppercase exactly when none
     has @('Changes_When_Uppercased'),
     and case-folded exactly when none
     has @('Changes_When_Casefolded').
     A string is cased exactly when some code point of its NFD
     has @('Changes_When_Casemapped').
     So a string none of whose code points in NFD
     has @('Changes_When_Casemapped') is titlecase.
     There is no such test for titlecase in general:
     whether toTitlecase changes a character
     depends on where the character is in its word.")
   (xdoc::p
    "The proofs use these facts about code points,
     which we check on every code point, for each version;
     so adding a version checks them for that version.
     The full case mappings and the full case folding
     of a code point are not empty,
     so a conversion that does not change a string
     does not change any of its characters.
     For a code point that has no canonical decomposition,
     as those of a string in NFD,
     each of the properties @('Changes_When_Lowercased'),
     @('Changes_When_Uppercased'), @('Changes_When_Titlecased')
     and @('Changes_When_Casefolded')
     holds exactly when the mapping of that name
     is not the code point itself.
     And a code point that has @('Changes_When_Titlecased')
     has @('Changes_When_Lowercased') or @('Changes_When_Uppercased'),
     so @('Changes_When_Casemapped') is the union of these two.")
   (xdoc::p
    "The theorems that rewrite a predicate to a test of a property
     are disabled by default."))

  (local
   (define string-case-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (lower (lowercase-mapping cp ver))
          (upper (uppercase-mapping cp ver))
          (title (titlecase-mapping cp ver))
          (folding (full-case-folding cp ver))
          (changes-lower (changes-when-lowercased-p cp ver))
          (changes-upper (changes-when-uppercased-p cp ver))
          (changes-title (changes-when-titlecased-p cp ver))
          (changes-folding (changes-when-casefolded-p cp ver)))
       (and (consp lower)
            (consp upper)
            (consp title)
            (consp folding)
            (or (not (undecomposable-p cp nil ver))
                (and (equal changes-lower (not (equal lower (list cp))))
                     (equal changes-upper (not (equal upper (list cp))))
                     (equal changes-title (not (equal title (list cp))))
                     (equal changes-folding
                            (not (equal folding (list cp))))))
            (or (not changes-title)
                changes-lower
                changes-upper)))
     :hooks nil))

  (local
   (std::deflist string-case-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (string-case-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel string-case-ok-listp-of-all-code-points
    (string-case-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable string-case-ok-listp-of-cons)

  (defrulel string-case-ok-holds
    (string-case-ok cp ver)
    :rule-classes nil
    :use (:instance string-case-ok-when-member-equal-of-string-case-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable string-case-ok)

  ;; Facts about code points.

  (defrule consp-of-lowercase-mapping
    (consp (lowercase-mapping cp ver))
    :rule-classes :type-prescription
    :enable string-case-ok
    :use string-case-ok-holds)

  (defrule consp-of-uppercase-mapping
    (consp (uppercase-mapping cp ver))
    :rule-classes :type-prescription
    :enable string-case-ok
    :use string-case-ok-holds)

  (defrule consp-of-titlecase-mapping
    (consp (titlecase-mapping cp ver))
    :rule-classes :type-prescription
    :enable string-case-ok
    :use string-case-ok-holds)

  (defrule consp-of-full-case-folding
    (consp (full-case-folding cp ver))
    :rule-classes :type-prescription
    :enable string-case-ok
    :use string-case-ok-holds)

  (defruled changes-when-case-mapped-when-undecomposable-p
    (implies (undecomposable-p cp nil ver)
             (and (equal (changes-when-lowercased-p cp ver)
                         (not (equal (lowercase-mapping cp ver)
                                     (list (code-point-fix cp)))))
                  (equal (changes-when-uppercased-p cp ver)
                         (not (equal (uppercase-mapping cp ver)
                                     (list (code-point-fix cp)))))
                  (equal (changes-when-titlecased-p cp ver)
                         (not (equal (titlecase-mapping cp ver)
                                     (list (code-point-fix cp)))))
                  (equal (changes-when-casefolded-p cp ver)
                         (not (equal (full-case-folding cp ver)
                                     (list (code-point-fix cp)))))))
    :enable string-case-ok
    :use string-case-ok-holds)

  (defrule changes-when-lowercased-or-uppercased-when-titlecased
    (implies (changes-when-titlecased-p cp ver)
             (or (changes-when-lowercased-p cp ver)
                 (changes-when-uppercased-p cp ver)))
    :rule-classes nil
    :enable string-case-ok
    :use string-case-ok-holds)

  (defruled changes-when-casemapped-p-in-terms-of-lowercased-and-uppercased
    (equal (changes-when-casemapped-p cp ver)
           (or (changes-when-lowercased-p cp ver)
               (changes-when-uppercased-p cp ver)))
    :enable changes-when-casemapped-p-in-terms-of-other-properties
    :use changes-when-lowercased-or-uppercased-when-titlecased)

  ;; A list lemma: a concatenation that is one element longer.

  (defrulel not-equal-of-append-when-len
    (implies (and (consp m)
                  (<= (len r) (len rr)))
             (not (equal (append m rr) r)))
    :rule-classes nil
    :cases ((equal (len (append m rr)) (len r)))
    :enable len)

  (defruledl equal-of-append-and-cons-when-len
    (implies (and (consp m)
                  (true-listp m)
                  (<= (len r) (len rr)))
             (equal (equal (append m rr) (cons c r))
                    (and (equal m (list c))
                         (equal rr r))))
    :cases ((consp (cdr m)))
    :enable append
    :use (:instance not-equal-of-append-when-len (m (cdr m))))

  ;; Lowercase.

  (defrulel consp-of-lowercase-mapping-in-context-when-code-point-p
    (implies (code-point-p cp)
             (consp (lowercase-mapping-in-context cp before after ver)))
    :rule-classes nil
    :cases ((equal cp #x03A3)))

  (defrulel consp-of-lowercase-mapping-in-context
    (consp (lowercase-mapping-in-context cp before after ver))
    :rule-classes :type-prescription
    :use (:instance consp-of-lowercase-mapping-in-context-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel len-of-to-lowercase-from-lower-bound
    (<= (len cps)
        (len (to-lowercase-from before cps ver)))
    :rule-classes :linear
    :induct (to-lowercase-from before cps ver)
    :enable (to-lowercase-from len))

  (defrulel lowercase-mapping-of-u+03a3
    (equal (lowercase-mapping #x03A3 ver)
           '(#x03C3))
    :enable (lowercase-mapping
             special-casings
             simple-lowercase-mapping
             simple-lowercase-mappings))

  (defrulel lowercase-mapping-in-context-unchanged-when-code-point-p
    (implies (and (code-point-p cp)
                  (undecomposable-p cp nil ver))
             (equal (equal (lowercase-mapping-in-context cp before after ver)
                           (list cp))
                    (not (changes-when-lowercased-p cp ver))))
    :rule-classes nil
    :cases ((equal cp #x03A3))
    :enable changes-when-case-mapped-when-undecomposable-p)

  (defrulel lowercase-mapping-in-context-unchanged
    (implies (undecomposable-p cp nil ver)
             (equal (equal (lowercase-mapping-in-context cp before after ver)
                           (list (code-point-fix cp)))
                    (not (changes-when-lowercased-p cp ver))))
    :use (:instance lowercase-mapping-in-context-unchanged-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel to-lowercase-from-unchanged
    (implies (undecomposable-listp cps nil ver)
             (equal (equal (to-lowercase-from before cps ver)
                           (code-point-list-fix cps))
                    (changes-when-lowercased-free-p cps ver)))
    :induct (to-lowercase-from before cps ver)
    :enable (to-lowercase-from
             code-point-list-fix
             equal-of-append-and-cons-when-len))

  (defruled lowercase-string-p-in-terms-of-changes-when-lowercased
    (equal (lowercase-string-p cps ver)
           (changes-when-lowercased-free-p (nfd cps ver) ver))
    :enable (lowercase-string-p
             to-lowercase)
    :disable to-lowercase-from-unchanged
    :use (:instance to-lowercase-from-unchanged
                    (before nil)
                    (cps (nfd cps ver))))

  ;; Uppercase.

  (defrulel len-of-to-uppercase-lower-bound
    (<= (len cps)
        (len (to-uppercase cps ver)))
    :rule-classes :linear
    :induct (to-uppercase cps ver)
    :enable (to-uppercase len))

  (defrulel uppercase-mapping-unchanged
    (implies (undecomposable-p cp nil ver)
             (equal (equal (uppercase-mapping cp ver)
                           (list (code-point-fix cp)))
                    (not (changes-when-uppercased-p cp ver))))
    :enable changes-when-case-mapped-when-undecomposable-p)

  (defrulel to-uppercase-unchanged
    (implies (undecomposable-listp cps nil ver)
             (equal (equal (to-uppercase cps ver)
                           (code-point-list-fix cps))
                    (changes-when-uppercased-free-p cps ver)))
    :induct (to-uppercase cps ver)
    :enable (to-uppercase
             code-point-list-fix
             equal-of-append-and-cons-when-len))

  (defruled uppercase-string-p-in-terms-of-changes-when-uppercased
    (equal (uppercase-string-p cps ver)
           (changes-when-uppercased-free-p (nfd cps ver) ver))
    :enable uppercase-string-p
    :disable to-uppercase-unchanged
    :use (:instance to-uppercase-unchanged
                    (cps (nfd cps ver))))

  ;; Case folding.

  (defrulel len-of-to-casefold-lower-bound
    (<= (len cps)
        (len (to-casefold cps ver)))
    :rule-classes :linear
    :induct (to-casefold cps ver)
    :enable (to-casefold len))

  (defrulel full-case-folding-unchanged
    (implies (undecomposable-p cp nil ver)
             (equal (equal (full-case-folding cp ver)
                           (list (code-point-fix cp)))
                    (not (changes-when-casefolded-p cp ver))))
    :enable changes-when-case-mapped-when-undecomposable-p)

  (defrulel to-casefold-unchanged
    (implies (undecomposable-listp cps nil ver)
             (equal (equal (to-casefold cps ver)
                           (code-point-list-fix cps))
                    (changes-when-casefolded-free-p cps ver)))
    :induct (to-casefold cps ver)
    :enable (to-casefold
             code-point-list-fix
             equal-of-append-and-cons-when-len))

  (defruled casefolded-string-p-in-terms-of-changes-when-casefolded
    (equal (casefolded-string-p cps ver)
           (changes-when-casefolded-free-p (nfd cps ver) ver))
    :enable casefolded-string-p
    :disable to-casefold-unchanged
    :use (:instance to-casefold-unchanged
                    (cps (nfd cps ver))))

  ;; Cased.

  (defrulel changes-when-casemapped-free-p-in-terms-of-the-other-two
    (equal (changes-when-casemapped-free-p x ver)
           (and (changes-when-lowercased-free-p x ver)
                (changes-when-uppercased-free-p x ver)))
    :induct (len x)
    :enable (len
             changes-when-casemapped-p-in-terms-of-lowercased-and-uppercased))

  (defrulel not-changes-when-titlecased-p-when-the-other-two
    (implies (and (not (changes-when-lowercased-p cp ver))
                  (not (changes-when-uppercased-p cp ver)))
             (not (changes-when-titlecased-p cp ver)))
    :use changes-when-lowercased-or-uppercased-when-titlecased)

  (defrulel titlecase-mapping-when-unchanged
    (implies (and (undecomposable-p cp nil ver)
                  (not (changes-when-lowercased-p cp ver))
                  (not (changes-when-uppercased-p cp ver)))
             (equal (titlecase-mapping cp ver)
                    (list (code-point-fix cp))))
    :disable not-changes-when-titlecased-p-when-the-other-two
    :use (not-changes-when-titlecased-p-when-the-other-two
          changes-when-case-mapped-when-undecomposable-p))

  (defrulel lowercase-mapping-in-context-when-unchanged
    (implies (and (undecomposable-p cp nil ver)
                  (not (changes-when-lowercased-p cp ver)))
             (equal (lowercase-mapping-in-context cp before after ver)
                    (list (code-point-fix cp))))
    :disable lowercase-mapping-in-context-unchanged
    :use lowercase-mapping-in-context-unchanged)

  (defrulel to-titlecase-from-when-unchanged
    (implies (and (undecomposable-listp cps nil ver)
                  (changes-when-lowercased-free-p cps ver)
                  (changes-when-uppercased-free-p cps ver))
             (equal (to-titlecase-from before cps titled ver)
                    (code-point-list-fix cps)))
    :induct (to-titlecase-from before cps titled ver)
    :enable (to-titlecase-from
             code-point-list-fix
             undecomposable-listp
             changes-when-lowercased-free-p
             changes-when-uppercased-free-p))

  (defruled cased-string-p-in-terms-of-changes-when-casemapped
    (equal (cased-string-p cps ver)
           (not (changes-when-casemapped-free-p (nfd cps ver) ver)))
    :enable (cased-string-p
             lowercase-string-p-in-terms-of-changes-when-lowercased
             uppercase-string-p-in-terms-of-changes-when-uppercased
             titlecase-string-p
             to-titlecase))

  (defrule titlecase-string-p-when-changes-when-casemapped-free-p
    (implies (changes-when-casemapped-free-p (nfd cps ver) ver)
             (titlecase-string-p cps ver))
    :enable (titlecase-string-p
             to-titlecase)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection string-case-detection-examples
  :short "Examples of case detection of strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the examples of [Unicode, Section 3.13.4].
     They hold in every supported version.")
   (xdoc::ul
    (xdoc::li
     "The string &ldquo;combining mark&rdquo; is lowercase,
      &ldquo;COMBINING MARK&rdquo; is uppercase,
      and &ldquo;Combining Mark&rdquo; is titlecase;
      &ldquo;Combining mark&rdquo; is none of the three.")
    (xdoc::li
     "The string &ldquo;heiss&rdquo; is case-folded;
      the same word written with
      U+00DF LATIN SMALL LETTER SHARP S is not.")
    (xdoc::li
     "Of the examples of [Unicode, Section 3.13.4, Table 3-18],
      the strings &ldquo;a&rdquo;, &ldquo;john smith&rdquo;,
      &ldquo;a2&rdquo; and &ldquo;3&rdquo; are lowercase;
      &ldquo;A&rdquo;, &ldquo;JOHN SMITH&rdquo;,
      &ldquo;A2&rdquo; and &ldquo;3&rdquo; are uppercase;
      and &ldquo;A&rdquo;, &ldquo;John Smith&rdquo;,
      &ldquo;A2&rdquo; and &ldquo;3&rdquo; are titlecase.
      So &ldquo;A2&rdquo; is both uppercase and titlecase,
      and &ldquo;3&rdquo; is all three.")
    (xdoc::li
     "The string &ldquo;123&rdquo; is not cased;
      &ldquo;abc&rdquo; and &ldquo;A12&rdquo; are cased.")))

  (defrulel string-case-detection-of-combining-mark-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (lower '(#x0063 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x006D #x0061 #x0072 #x006B))
         (upper '(#x0043 #x004F #x004D #x0042 #x0049 #x004E #x0049
                  #x004E #x0047 #x0020 #x004D #x0041 #x0052 #x004B))
         (title '(#x0043 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x004D #x0061 #x0072 #x006B))
         (mixed '(#x0043 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x006D #x0061 #x0072 #x006B)))
      (and (lowercase-string-p lower ver)
           (uppercase-string-p upper ver)
           (titlecase-string-p title ver)
           (not (lowercase-string-p mixed ver))
           (not (uppercase-string-p mixed ver))
           (not (titlecase-string-p mixed ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule string-case-detection-of-combining-mark-examples
    (b* ((lower '(#x0063 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x006D #x0061 #x0072 #x006B))
         (upper '(#x0043 #x004F #x004D #x0042 #x0049 #x004E #x0049
                  #x004E #x0047 #x0020 #x004D #x0041 #x0052 #x004B))
         (title '(#x0043 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x004D #x0061 #x0072 #x006B))
         (mixed '(#x0043 #x006F #x006D #x0062 #x0069 #x006E #x0069
                  #x006E #x0067 #x0020 #x006D #x0061 #x0072 #x006B)))
      (and (lowercase-string-p lower ver)
           (uppercase-string-p upper ver)
           (titlecase-string-p title ver)
           (not (lowercase-string-p mixed ver))
           (not (uppercase-string-p mixed ver))
           (not (titlecase-string-p mixed ver))))
    :rule-classes nil
    :use string-case-detection-of-combining-mark-examples-at-version-fix)

  (defrulel casefolded-string-p-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (casefolded-string-p '(#x0068 #x0065 #x0069 #x0073 #x0073) ver)
           (not (casefolded-string-p '(#x0068 #x0065 #x0069 #x00DF) ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule casefolded-string-p-examples
    (and (casefolded-string-p '(#x0068 #x0065 #x0069 #x0073 #x0073) ver)
         (not (casefolded-string-p '(#x0068 #x0065 #x0069 #x00DF) ver)))
    :rule-classes nil
    :use casefolded-string-p-examples-at-version-fix)

  (defrulel string-case-detection-table-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (john-lower '(#x006A #x006F #x0068 #x006E #x0020 #x0073
                        #x006D #x0069 #x0074 #x0068))
         (john-upper '(#x004A #x004F #x0048 #x004E #x0020 #x0053
                        #x004D #x0049 #x0054 #x0048))
         (john-title '(#x004A #x006F #x0068 #x006E #x0020 #x0053
                        #x006D #x0069 #x0074 #x0068)))
      (and (lowercase-string-p '(#x0061) ver)
           (lowercase-string-p john-lower ver)
           (lowercase-string-p '(#x0061 #x0032) ver)
           (lowercase-string-p '(#x0033) ver)
           (uppercase-string-p '(#x0041) ver)
           (uppercase-string-p john-upper ver)
           (uppercase-string-p '(#x0041 #x0032) ver)
           (uppercase-string-p '(#x0033) ver)
           (titlecase-string-p '(#x0041) ver)
           (titlecase-string-p john-title ver)
           (titlecase-string-p '(#x0041 #x0032) ver)
           (titlecase-string-p '(#x0033) ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule string-case-detection-table-examples
    (b* ((john-lower '(#x006A #x006F #x0068 #x006E #x0020 #x0073
                        #x006D #x0069 #x0074 #x0068))
         (john-upper '(#x004A #x004F #x0048 #x004E #x0020 #x0053
                        #x004D #x0049 #x0054 #x0048))
         (john-title '(#x004A #x006F #x0068 #x006E #x0020 #x0053
                        #x006D #x0069 #x0074 #x0068)))
      (and (lowercase-string-p '(#x0061) ver)
           (lowercase-string-p john-lower ver)
           (lowercase-string-p '(#x0061 #x0032) ver)
           (lowercase-string-p '(#x0033) ver)
           (uppercase-string-p '(#x0041) ver)
           (uppercase-string-p john-upper ver)
           (uppercase-string-p '(#x0041 #x0032) ver)
           (uppercase-string-p '(#x0033) ver)
           (titlecase-string-p '(#x0041) ver)
           (titlecase-string-p john-title ver)
           (titlecase-string-p '(#x0041 #x0032) ver)
           (titlecase-string-p '(#x0033) ver)))
    :rule-classes nil
    :use string-case-detection-table-examples-at-version-fix)

  (defrulel cased-string-p-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (not (cased-string-p '(#x0031 #x0032 #x0033) ver))
           (cased-string-p '(#x0061 #x0062 #x0063) ver)
           (cased-string-p '(#x0041 #x0031 #x0032) ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule cased-string-p-examples
    (and (not (cased-string-p '(#x0031 #x0032 #x0033) ver))
         (cased-string-p '(#x0061 #x0062 #x0063) ver)
         (cased-string-p '(#x0041 #x0031 #x0032) ver))
    :rule-classes nil
    :use cased-string-p-examples-at-version-fix))
