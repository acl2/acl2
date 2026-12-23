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
(include-book "case-mappings")
(include-book "case-folding")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-folding-by-case-mappings
  :parents (case-folding nonstandard-definitions)
  :short "Comparing strings without regard to case
          by the simple uppercase mapping
          followed by the simple lowercase mapping,
          and how that relates to the simple case folding."
  :long
  (xdoc::topstring
   (xdoc::p
    "One way to compare two strings without regard to case
     is to map each character to its simple uppercase mapping
     and the result to its simple lowercase mapping,
     and to compare the results
     (see @(tsee simple-uppercase-mapping)
     and @(tsee simple-lowercase-mapping)).
     The Unicode Standard does not define this comparison.
     Some programming languages define
     their caseless comparison of strings this way:
     see @(see unicode-coverage).")
   (xdoc::p
    "The simple case folding (see @(tsee to-simple-casefold))
     is the comparison of that kind that the Unicode Standard defines
     [Unicode, Section 3.13.3].
     The two mappings of a character can differ:
     U+AB70 CHEROKEE SMALL LETTER A is its own lowercase of uppercase
     and folds to U+13A0 CHEROKEE LETTER A.
     What matters for a comparison is which characters are made equal.
     The theorems in @(see case-folding-by-case-mappings-theorems) say that
     the two ways make the same characters equal,
     and so the same strings,
     apart from a few characters that they list:
     five in Unicode 16.0.0 and 17.0.0, and six in Unicode 18.0.0.
     See @(tsee simple-lowercase-of-uppercase-exceptions)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define simple-lowercase-of-uppercase ((cp code-point-p) (ver versionp))
  :returns (new-cp code-point-p)
  :short "The simple lowercase mapping
          of the simple uppercase mapping of a code point,
          in a version of Unicode."
  (simple-lowercase-mapping (simple-uppercase-mapping cp ver) ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define to-simple-lowercase-of-uppercase ((cps code-point-listp)
                                          (ver versionp))
  :returns (new-cps code-point-listp)
  :short "Map each character of a string
          to the simple lowercase mapping of its simple uppercase mapping,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has as many code points as the string."))
  (if (endp cps)
      nil
    (cons (simple-lowercase-of-uppercase (car cps) ver)
          (to-simple-lowercase-of-uppercase (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv to-simple-lowercase-of-uppercase
    :hints (("Goal"
             :induct (to-simple-lowercase-of-uppercase cps ver)
             :expand ((to-simple-lowercase-of-uppercase cps ver)
                      (to-simple-lowercase-of-uppercase
                       (code-point-list-fix cps) ver)))))

  (defrule len-of-to-simple-lowercase-of-uppercase
    (equal (len (to-simple-lowercase-of-uppercase cps ver))
           (len cps))
    :induct (to-simple-lowercase-of-uppercase cps ver)
    :enable len))

;;;;;;;;;;;;;;;;;;;;

(define simple-lowercase-of-uppercase-exceptions ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points for which the simple lowercase mapping
          of the simple uppercase mapping
          does not agree with the simple case folding,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point is in this list when
     its simple case folding is not that
     of its lowercase of uppercase,
     or its lowercase of uppercase is not that
     of its simple case folding
     (see @(see case-folding-by-case-mappings-theorems)).")
   (xdoc::ul
    (xdoc::li
     "U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE
      and U+0131 LATIN SMALL LETTER DOTLESS I.
      Their lowercase of uppercase is
      U+0069 LATIN SMALL LETTER I,
      and each of them is its own simple case folding.
      So the mappings make these two equal to the letter i,
      and the folding does not.")
    (xdoc::li
     "U+1FD3 GREEK SMALL LETTER IOTA WITH DIALYTIKA AND OXIA,
      U+1FE3 GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND OXIA
      and U+FB05 LATIN SMALL LIGATURE LONG S T.
      They fold to
      U+0390 GREEK SMALL LETTER IOTA WITH DIALYTIKA AND TONOS,
      U+03B0 GREEK SMALL LETTER UPSILON WITH DIALYTIKA AND TONOS
      and U+FB06 LATIN SMALL LIGATURE ST;
      none of these six has a simple uppercase mapping
      other than itself.
      So the folding makes the two letters of each pair equal,
      and the mappings do not.")
    (xdoc::li
     "From Unicode 18.0.0,
      U+1DF95 LATIN SMALL LIGATURE LONG S WITH DESCENDER S,
      which folds to U+00DF LATIN SMALL LETTER SHARP S
      and has no simple uppercase mapping other than itself,
      as U+00DF has none."))
   (xdoc::p
    "A new version of Unicode can have more:
     the theorems are checked on every code point for each version,
     and the check fails for a version whose list is not complete."))
  (version-case ver
                :v16.0.0 '(#x0130 #x0131 #x1FD3 #x1FE3 #xFB05)
                :v17.0.0 '(#x0130 #x0131 #x1FD3 #x1FE3 #xFB05)
                :v18.0.0 '(#x0130 #x0131 #x1FD3 #x1FE3 #xFB05 #x1DF95))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-by-case-mappings-theorems
  :short "The simple lowercase mapping of the simple uppercase mapping
          and the simple case folding
          make the same characters equal,
          apart from the listed exceptions."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a code point that is not in the list
     @(tsee simple-lowercase-of-uppercase-exceptions),
     the simple case folding of its lowercase of uppercase
     is its simple case folding,
     and the lowercase of uppercase of its simple case folding
     is its lowercase of uppercase.
     So two code points that are not in the list
     have the same lowercase of uppercase
     exactly when they have the same simple case folding;
     and two strings without code points of the list
     are mapped to the same string by one
     exactly when they are by the other.")
   (xdoc::p
    "We prove the first two facts by checking them on every code point,
     for each version; so adding a version checks them for that version.
     The same check says that every code point of the list
     fails one of the two: the list has nothing that is not needed."))

  (local
   (define agreement-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (mapped (simple-lowercase-of-uppercase cp ver))
          (folded (simple-case-folding cp ver))
          (agree (and (equal (simple-case-folding mapped ver)
                             folded)
                      (equal (simple-lowercase-of-uppercase folded ver)
                             mapped))))
       (equal agree
              (not (member-equal
                    cp (simple-lowercase-of-uppercase-exceptions ver)))))
     :hooks nil))

  (local
   (std::deflist agreement-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (agreement-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel agreement-ok-listp-of-all-code-points
    (agreement-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable agreement-ok-listp-of-cons)

  (defrulel agreement-ok-holds
    (agreement-ok cp ver)
    :rule-classes nil
    :use (:instance agreement-ok-when-member-equal-of-agreement-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable agreement-ok)

  ;; Code points.

  (defrule simple-case-folding-of-simple-lowercase-of-uppercase
    (implies (not (member-equal
                   (code-point-fix cp)
                   (simple-lowercase-of-uppercase-exceptions ver)))
             (equal (simple-case-folding
                     (simple-lowercase-of-uppercase cp ver) ver)
                    (simple-case-folding cp ver)))
    :enable agreement-ok
    :use agreement-ok-holds)

  (defrule simple-lowercase-of-uppercase-of-simple-case-folding
    (implies (not (member-equal
                   (code-point-fix cp)
                   (simple-lowercase-of-uppercase-exceptions ver)))
             (equal (simple-lowercase-of-uppercase
                     (simple-case-folding cp ver) ver)
                    (simple-lowercase-of-uppercase cp ver)))
    :enable agreement-ok
    :use agreement-ok-holds)

  (defrule simple-lowercase-of-uppercase-exception-fails
    (implies (member-equal (code-point-fix cp)
                           (simple-lowercase-of-uppercase-exceptions ver))
             (not (and (equal (simple-case-folding
                               (simple-lowercase-of-uppercase cp ver) ver)
                              (simple-case-folding cp ver))
                       (equal (simple-lowercase-of-uppercase
                               (simple-case-folding cp ver) ver)
                              (simple-lowercase-of-uppercase cp ver)))))
    :rule-classes nil
    :enable agreement-ok
    :use agreement-ok-holds)

  (defruled equal-of-simple-lowercase-of-uppercase-in-terms-of-folding
    (implies (and (not (member-equal
                        (code-point-fix cp1)
                        (simple-lowercase-of-uppercase-exceptions ver)))
                  (not (member-equal
                        (code-point-fix cp2)
                        (simple-lowercase-of-uppercase-exceptions ver))))
             (equal (equal (simple-lowercase-of-uppercase cp1 ver)
                           (simple-lowercase-of-uppercase cp2 ver))
                    (equal (simple-case-folding cp1 ver)
                           (simple-case-folding cp2 ver))))
    :disable (simple-case-folding-of-simple-lowercase-of-uppercase
              simple-lowercase-of-uppercase-of-simple-case-folding)
    :use ((:instance simple-case-folding-of-simple-lowercase-of-uppercase
                     (cp cp1))
          (:instance simple-case-folding-of-simple-lowercase-of-uppercase
                     (cp cp2))
          (:instance simple-lowercase-of-uppercase-of-simple-case-folding
                     (cp cp1))
          (:instance simple-lowercase-of-uppercase-of-simple-case-folding
                     (cp cp2))))

  ;; Strings.

  (defrulel not-member-equal-of-0-and-exceptions
    (not (member-equal 0 (simple-lowercase-of-uppercase-exceptions ver)))
    :enable simple-lowercase-of-uppercase-exceptions)

  (defrulel code-point-fix-of-car-when-no-exceptions
    (implies (and (consp cps)
                  (not (intersectp-equal
                        cps
                        (simple-lowercase-of-uppercase-exceptions ver))))
             (not (member-equal
                   (code-point-fix (car cps))
                   (simple-lowercase-of-uppercase-exceptions ver))))
    :enable (code-point-fix
             intersectp-equal))

  (defrulel not-intersectp-equal-of-cdr-when-no-exceptions
    (implies (and (consp cps)
                  (not (intersectp-equal
                        cps
                        (simple-lowercase-of-uppercase-exceptions ver))))
             (not (intersectp-equal
                   (cdr cps)
                   (simple-lowercase-of-uppercase-exceptions ver))))
    :enable intersectp-equal)

  (defrule to-simple-casefold-of-to-simple-lowercase-of-uppercase
    (implies (not (intersectp-equal
                   cps (simple-lowercase-of-uppercase-exceptions ver)))
             (equal (to-simple-casefold
                     (to-simple-lowercase-of-uppercase cps ver) ver)
                    (to-simple-casefold cps ver)))
    :induct (to-simple-lowercase-of-uppercase cps ver)
    :enable (to-simple-lowercase-of-uppercase
             to-simple-casefold))

  (defrule to-simple-lowercase-of-uppercase-of-to-simple-casefold
    (implies (not (intersectp-equal
                   cps (simple-lowercase-of-uppercase-exceptions ver)))
             (equal (to-simple-lowercase-of-uppercase
                     (to-simple-casefold cps ver) ver)
                    (to-simple-lowercase-of-uppercase cps ver)))
    :induct (to-simple-lowercase-of-uppercase cps ver)
    :enable (to-simple-lowercase-of-uppercase
             to-simple-casefold))

  (defruled equal-of-to-simple-lowercase-of-uppercase-in-terms-of-folding
    (implies (and (not (intersectp-equal
                        cps1 (simple-lowercase-of-uppercase-exceptions ver)))
                  (not (intersectp-equal
                        cps2 (simple-lowercase-of-uppercase-exceptions ver))))
             (equal (equal (to-simple-lowercase-of-uppercase cps1 ver)
                           (to-simple-lowercase-of-uppercase cps2 ver))
                    (equal (to-simple-casefold cps1 ver)
                           (to-simple-casefold cps2 ver))))
    :disable (to-simple-casefold-of-to-simple-lowercase-of-uppercase
              to-simple-lowercase-of-uppercase-of-to-simple-casefold)
    :use ((:instance to-simple-casefold-of-to-simple-lowercase-of-uppercase
                     (cps cps1))
          (:instance to-simple-casefold-of-to-simple-lowercase-of-uppercase
                     (cps cps2))
          (:instance to-simple-lowercase-of-uppercase-of-to-simple-casefold
                     (cps cps1))
          (:instance to-simple-lowercase-of-uppercase-of-to-simple-casefold
                     (cps cps2)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-folding-by-case-mappings-examples
  :short "Examples of the simple lowercase mapping
          of the simple uppercase mapping."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first examples hold in every supported version.
     The lowercase of uppercase of
     U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE,
     of U+0131 LATIN SMALL LETTER DOTLESS I
     and of U+0049 LATIN CAPITAL LETTER I
     is U+0069 LATIN SMALL LETTER I;
     U+0130 and U+0131 are their own simple case foldings,
     and U+0049 folds to U+0069.
     U+1FD3 and U+0390 are their own lowercase of uppercase
     and fold to U+0390;
     U+1FE3 and U+03B0 are their own
     and fold to U+03B0;
     U+FB05 and U+FB06 are their own
     and fold to U+FB06.
     See @(tsee simple-lowercase-of-uppercase-exceptions)
     for the names of these characters.")
   (xdoc::p
    "U+AB70 CHEROKEE SMALL LETTER A is its own lowercase of uppercase
     and folds to U+13A0 CHEROKEE LETTER A;
     U+13A0 has the lowercase of uppercase U+AB70 and folds to itself.
     So the two mappings differ on both letters
     and make the two letters equal.")
   (xdoc::p
    "In Unicode 18.0.0,
     U+1DF95 and U+00DF are their own lowercase of uppercase
     and fold to U+00DF."))

  (defrulel simple-lowercase-of-uppercase-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (simple-lowercase-of-uppercase #x0130 ver) #x0069)
           (equal (simple-lowercase-of-uppercase #x0131 ver) #x0069)
           (equal (simple-lowercase-of-uppercase #x0049 ver) #x0069)
           (equal (simple-case-folding #x0130 ver) #x0130)
           (equal (simple-case-folding #x0131 ver) #x0131)
           (equal (simple-case-folding #x0049 ver) #x0069)
           (equal (simple-lowercase-of-uppercase #x1FD3 ver) #x1FD3)
           (equal (simple-lowercase-of-uppercase #x0390 ver) #x0390)
           (equal (simple-case-folding #x1FD3 ver) #x0390)
           (equal (simple-case-folding #x0390 ver) #x0390)
           (equal (simple-lowercase-of-uppercase #x1FE3 ver) #x1FE3)
           (equal (simple-lowercase-of-uppercase #x03B0 ver) #x03B0)
           (equal (simple-case-folding #x1FE3 ver) #x03B0)
           (equal (simple-case-folding #x03B0 ver) #x03B0)
           (equal (simple-lowercase-of-uppercase #xFB05 ver) #xFB05)
           (equal (simple-lowercase-of-uppercase #xFB06 ver) #xFB06)
           (equal (simple-case-folding #xFB05 ver) #xFB06)
           (equal (simple-case-folding #xFB06 ver) #xFB06)
           (equal (simple-lowercase-of-uppercase #xAB70 ver) #xAB70)
           (equal (simple-lowercase-of-uppercase #x13A0 ver) #xAB70)
           (equal (simple-case-folding #xAB70 ver) #x13A0)
           (equal (simple-case-folding #x13A0 ver) #x13A0)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule simple-lowercase-of-uppercase-examples
    (and (equal (simple-lowercase-of-uppercase #x0130 ver) #x0069)
         (equal (simple-lowercase-of-uppercase #x0131 ver) #x0069)
         (equal (simple-lowercase-of-uppercase #x0049 ver) #x0069)
         (equal (simple-case-folding #x0130 ver) #x0130)
         (equal (simple-case-folding #x0131 ver) #x0131)
         (equal (simple-case-folding #x0049 ver) #x0069)
         (equal (simple-lowercase-of-uppercase #x1FD3 ver) #x1FD3)
         (equal (simple-lowercase-of-uppercase #x0390 ver) #x0390)
         (equal (simple-case-folding #x1FD3 ver) #x0390)
         (equal (simple-case-folding #x0390 ver) #x0390)
         (equal (simple-lowercase-of-uppercase #x1FE3 ver) #x1FE3)
         (equal (simple-lowercase-of-uppercase #x03B0 ver) #x03B0)
         (equal (simple-case-folding #x1FE3 ver) #x03B0)
         (equal (simple-case-folding #x03B0 ver) #x03B0)
         (equal (simple-lowercase-of-uppercase #xFB05 ver) #xFB05)
         (equal (simple-lowercase-of-uppercase #xFB06 ver) #xFB06)
         (equal (simple-case-folding #xFB05 ver) #xFB06)
         (equal (simple-case-folding #xFB06 ver) #xFB06)
         (equal (simple-lowercase-of-uppercase #xAB70 ver) #xAB70)
         (equal (simple-lowercase-of-uppercase #x13A0 ver) #xAB70)
         (equal (simple-case-folding #xAB70 ver) #x13A0)
         (equal (simple-case-folding #x13A0 ver) #x13A0))
    :rule-classes nil
    :use simple-lowercase-of-uppercase-examples-at-version-fix)

  (defrule simple-lowercase-of-uppercase-of-u+1df95-example
    (b* ((ver (version-v18.0.0)))
      (and (equal (simple-lowercase-of-uppercase #x1DF95 ver) #x1DF95)
           (equal (simple-lowercase-of-uppercase #x00DF ver) #x00DF)
           (equal (simple-case-folding #x1DF95 ver) #x00DF)
           (equal (simple-case-folding #x00DF ver) #x00DF)))
    :rule-classes nil))
