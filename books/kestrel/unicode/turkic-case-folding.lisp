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
(include-book "case-folding")
(include-book "normalization")

(include-book "data/v16.0.0/case-folding")
(include-book "data/v17.0.0/case-folding")
(include-book "data/v18.0.0/case-folding")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ turkic-case-folding
  :parents (case-folding)
  :short "The case foldings for Turkic languages."
  :long
  (xdoc::topstring
   (xdoc::p
    "The file @('CaseFolding.txt') of the Unicode Character Database
     has two lines with the status @('T'):
     U+0049 LATIN CAPITAL LETTER I folds to
     U+0131 LATIN SMALL LETTER DOTLESS I,
     and U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
     folds to U+0069 LATIN SMALL LETTER I.
     The file says that, for the Turkic languages
     (it names Turkish and Azerbaijani),
     these mappings can be used
     in place of the normal mappings of the two characters,
     and that by default they are left out.
     The default foldings are in @(see case-folding).
     Here are the foldings with the two lines,
     which fold the two letters as Turkish and Azerbaijani pair them
     (see @(see tailored-case-conversions)).")
   (xdoc::p
    "Each of the two lines maps to one code point,
     so it takes the place of both the simple and the full folding
     of its code point.
     Every other code point folds as by default.
     See @(see turkic-case-folding-theorems).")
   (xdoc::p
    "The file notes that these foldings
     do not keep canonical equivalence without more processing:
     U+0130 and its canonical decomposition,
     U+0049 followed by U+0307 COMBINING DOT ABOVE,
     fold to strings that are not canonically equivalent.
     See @(see turkic-case-folding-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define turkic-case-foldings ((ver versionp))
  :returns (map simple-case-mapping-mapp)
  :short "The map from code points to their folding for Turkic languages,
          for the code points of the lines of @('CaseFolding.txt')
          with the status @('T'), in a version of Unicode."
  (version-case ver
                :v16.0.0 *turkic-case-folding-v16.0.0*
                :v17.0.0 *turkic-case-folding-v17.0.0*
                :v18.0.0 *turkic-case-folding-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define turkic-simple-case-folding ((cp code-point-p) (ver versionp))
  :returns (folding code-point-p)
  :short "The simple case folding of a code point for Turkic languages,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the mapping of the line of @('CaseFolding.txt')
     with the status @('T') for the code point, if there is one,
     and otherwise its @('Simple_Case_Folding')."))
  (or (simple-case-mapping-map-lookup cp (turkic-case-foldings ver))
      (simple-case-folding cp ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define turkic-full-case-folding ((cp code-point-p) (ver versionp))
  :returns (folding code-point-listp)
  :short "The full case folding of a code point for Turkic languages,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the mapping of the line of @('CaseFolding.txt')
     with the status @('T') for the code point, if there is one,
     and otherwise its @('Case_Folding')."))
  (b* ((mapping? (simple-case-mapping-map-lookup cp
                                                 (turkic-case-foldings ver))))
    (if mapping?
        (list mapping?)
      (full-case-folding cp ver)))
  :hooks (:fix)

  ///

  (defrule true-listp-of-turkic-full-case-folding
    (true-listp (turkic-full-case-folding cp ver))
    :rule-classes :type-prescription
    :use code-point-listp-of-turkic-full-case-folding
    :disable code-point-listp-of-turkic-full-case-folding))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define to-turkic-casefold ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The full case folding of a string for Turkic languages,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its full case folding
     for Turkic languages:
     this is toCasefold(X) [Unicode, Section 3.13.3, R4]
     with the two mappings of the status @('T')."))
  (if (endp cps)
      nil
    (append (turkic-full-case-folding (car cps) ver)
            (to-turkic-casefold (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-turkic-casefold
    :hints (("Goal"
             :induct (to-turkic-casefold cps ver)
             :expand ((to-turkic-casefold cps ver)
                      (to-turkic-casefold (code-point-list-fix cps) ver)))))

  (defrule to-turkic-casefold-of-nil
    (equal (to-turkic-casefold nil ver) nil))

  (defrule to-turkic-casefold-of-cons
    (equal (to-turkic-casefold (cons cp cps) ver)
           (append (turkic-full-case-folding cp ver)
                   (to-turkic-casefold cps ver))))

  (defrule to-turkic-casefold-of-append
    (equal (to-turkic-casefold (append cps1 cps2) ver)
           (append (to-turkic-casefold cps1 ver)
                   (to-turkic-casefold cps2 ver)))
    :induct (to-turkic-casefold cps1 ver)))

;;;;;;;;;;;;;;;;;;;;

(define to-turkic-simple-casefold ((cps code-point-listp) (ver versionp))
  :returns (new-cps code-point-listp)
  :short "The simple case folding of a string for Turkic languages,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character is mapped to its simple case folding
     for Turkic languages,
     so the result has as many code points as the string."))
  (if (endp cps)
      nil
    (cons (turkic-simple-case-folding (car cps) ver)
          (to-turkic-simple-casefold (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-turkic-simple-casefold
    :hints (("Goal"
             :induct (to-turkic-simple-casefold cps ver)
             :expand ((to-turkic-simple-casefold cps ver)
                      (to-turkic-simple-casefold (code-point-list-fix cps)
                                                 ver)))))

  (defrule len-of-to-turkic-simple-casefold
    (equal (len (to-turkic-simple-casefold cps ver))
           (len cps))
    :induct (to-turkic-simple-casefold cps ver)
    :enable len))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection turkic-case-folding-theorems
  :short "Theorems about the case foldings for Turkic languages."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two foldings map U+0049 LATIN CAPITAL LETTER I
     to U+0131 LATIN SMALL LETTER DOTLESS I,
     and U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
     to U+0069 LATIN SMALL LETTER I.
     Every other code point has its default foldings,
     so a string without the two letters is folded as by default.")
   (xdoc::p
    "Folding a folded string, with either folding, does not change it.")
   (xdoc::p
    "The theorems are proved by checking them on every code point,
     for each version; so adding a version checks them for that version."))

  (defrule turkic-case-foldings-of-u+0049-and-u+0130
    (and (equal (turkic-full-case-folding #x0049 ver) '(#x0131))
         (equal (turkic-full-case-folding #x0130 ver) '(#x0069))
         (equal (turkic-simple-case-folding #x0049 ver) #x0131)
         (equal (turkic-simple-case-folding #x0130 ver) #x0069))
    :enable (version-fix-in-terms-of-version-case
             turkic-full-case-folding
             turkic-simple-case-folding
             turkic-case-foldings
             simple-case-mapping-map-lookup))

  (local
   (define turkic-folding-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((folding (turkic-full-case-folding cp ver))
          (simple (turkic-simple-case-folding cp ver)))
       (and (or (equal (code-point-fix cp) #x0049)
                (equal (code-point-fix cp) #x0130)
                (and (equal folding (full-case-folding cp ver))
                     (equal simple (simple-case-folding cp ver))))
            (equal (to-turkic-casefold folding ver) folding)
            (equal (turkic-simple-case-folding simple ver) simple)))
     :hooks nil))

  (local
   (std::deflist turkic-folding-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (turkic-folding-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel turkic-folding-ok-listp-of-all-code-points
    (turkic-folding-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable turkic-folding-ok-listp-of-cons)

  (defrulel turkic-folding-ok-holds
    (turkic-folding-ok cp ver)
    :rule-classes nil
    :use (:instance
          turkic-folding-ok-when-member-equal-of-turkic-folding-ok-listp
          (acl2::a (code-point-fix cp))
          (x (all-code-points))
          (ver (version-fix ver)))
    :enable turkic-folding-ok)

  (defrule turkic-full-case-folding-when-not-u+0049-or-u+0130
    (implies (and (not (equal (code-point-fix cp) #x0049))
                  (not (equal (code-point-fix cp) #x0130)))
             (equal (turkic-full-case-folding cp ver)
                    (full-case-folding cp ver)))
    :enable turkic-folding-ok
    :use turkic-folding-ok-holds)

  (defrule turkic-simple-case-folding-when-not-u+0049-or-u+0130
    (implies (and (not (equal (code-point-fix cp) #x0049))
                  (not (equal (code-point-fix cp) #x0130)))
             (equal (turkic-simple-case-folding cp ver)
                    (simple-case-folding cp ver)))
    :enable turkic-folding-ok
    :use turkic-folding-ok-holds)

  (defrule to-turkic-casefold-when-no-u+0049-or-u+0130
    (implies (and (not (member-equal #x0049 (code-point-list-fix cps)))
                  (not (member-equal #x0130 (code-point-list-fix cps))))
             (equal (to-turkic-casefold cps ver)
                    (to-casefold cps ver)))
    :induct (to-turkic-casefold cps ver)
    :enable (to-turkic-casefold
             to-casefold
             code-point-list-fix))

  (defrule to-turkic-simple-casefold-when-no-u+0049-or-u+0130
    (implies (and (not (member-equal #x0049 (code-point-list-fix cps)))
                  (not (member-equal #x0130 (code-point-list-fix cps))))
             (equal (to-turkic-simple-casefold cps ver)
                    (to-simple-casefold cps ver)))
    :induct (to-turkic-simple-casefold cps ver)
    :enable (to-turkic-simple-casefold
             to-simple-casefold
             code-point-list-fix))

  ;; Folding twice.

  (defrule to-turkic-casefold-of-turkic-full-case-folding
    (equal (to-turkic-casefold (turkic-full-case-folding cp ver) ver)
           (turkic-full-case-folding cp ver))
    :enable turkic-folding-ok
    :use turkic-folding-ok-holds)

  (defrule turkic-simple-case-folding-of-turkic-simple-case-folding
    (equal (turkic-simple-case-folding (turkic-simple-case-folding cp ver)
                                       ver)
           (turkic-simple-case-folding cp ver))
    :enable turkic-folding-ok
    :use turkic-folding-ok-holds)

  (defrule to-turkic-casefold-of-to-turkic-casefold
    (equal (to-turkic-casefold (to-turkic-casefold cps ver) ver)
           (to-turkic-casefold cps ver))
    :induct (to-turkic-casefold cps ver)
    :enable to-turkic-casefold
    :disable to-turkic-casefold-when-no-u+0049-or-u+0130)

  (defrule to-turkic-simple-casefold-of-to-turkic-simple-casefold
    (equal (to-turkic-simple-casefold (to-turkic-simple-casefold cps ver)
                                      ver)
           (to-turkic-simple-casefold cps ver))
    :induct (to-turkic-simple-casefold cps ver)
    :enable to-turkic-simple-casefold
    :disable to-turkic-simple-casefold-when-no-u+0049-or-u+0130))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection turkic-case-folding-examples
  :short "Examples of the case foldings for Turkic languages."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in every supported version.")
   (xdoc::p
    "The word TITLE is folded to
     the letter t, U+0131 LATIN SMALL LETTER DOTLESS I,
     and the letters t, l and e;
     the default folding gives title.
     The word title is folded to itself by both.")
   (xdoc::p
    "U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
     is folded to U+0069 LATIN SMALL LETTER I.
     Its canonical decomposition,
     U+0049 LATIN CAPITAL LETTER I and U+0307 COMBINING DOT ABOVE,
     is folded to U+0131 and U+0307.
     The two results are not canonically equivalent:
     their Normalization Forms D differ.
     The default folding maps both to U+0069 and U+0307."))

  (defrulel turkic-case-folding-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (to-turkic-casefold
                   '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                  '(#x0074 #x0131 #x0074 #x006C #x0065))
           (equal (to-casefold '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                  '(#x0074 #x0069 #x0074 #x006C #x0065))
           (equal (to-turkic-casefold
                   '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                  '(#x0074 #x0069 #x0074 #x006C #x0065))
           (equal (to-casefold '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                  '(#x0074 #x0069 #x0074 #x006C #x0065))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkic-case-folding-examples
    (and (equal (to-turkic-casefold
                 '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                '(#x0074 #x0131 #x0074 #x006C #x0065))
         (equal (to-casefold '(#x0054 #x0049 #x0054 #x004C #x0045) ver)
                '(#x0074 #x0069 #x0074 #x006C #x0065))
         (equal (to-turkic-casefold
                 '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                '(#x0074 #x0069 #x0074 #x006C #x0065))
         (equal (to-casefold '(#x0074 #x0069 #x0074 #x006C #x0065) ver)
                '(#x0074 #x0069 #x0074 #x006C #x0065)))
    :rule-classes nil
    :use turkic-case-folding-examples-at-version-fix)

  (defrulel turkic-case-folding-of-u+0130-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (nfd '(#x0130) ver)
                  '(#x0049 #x0307))
           (equal (to-turkic-casefold '(#x0130) ver)
                  '(#x0069))
           (equal (to-turkic-casefold '(#x0049 #x0307) ver)
                  '(#x0131 #x0307))
           (equal (nfd '(#x0069) ver)
                  '(#x0069))
           (equal (nfd '(#x0131 #x0307) ver)
                  '(#x0131 #x0307))
           (equal (to-casefold '(#x0130) ver)
                  '(#x0069 #x0307))
           (equal (to-casefold '(#x0049 #x0307) ver)
                  '(#x0069 #x0307))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule turkic-case-folding-of-u+0130-examples
    (and (equal (nfd '(#x0130) ver)
                '(#x0049 #x0307))
         (equal (to-turkic-casefold '(#x0130) ver)
                '(#x0069))
         (equal (to-turkic-casefold '(#x0049 #x0307) ver)
                '(#x0131 #x0307))
         (equal (nfd '(#x0069) ver)
                '(#x0069))
         (equal (nfd '(#x0131 #x0307) ver)
                '(#x0131 #x0307))
         (equal (to-casefold '(#x0130) ver)
                '(#x0069 #x0307))
         (equal (to-casefold '(#x0049 #x0307) ver)
                '(#x0069 #x0307)))
    :rule-classes nil
    :use turkic-case-folding-of-u+0130-examples-at-version-fix))
