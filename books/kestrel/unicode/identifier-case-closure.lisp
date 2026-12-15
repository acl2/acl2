; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "xid")
(include-book "case-mappings")
(include-book "case-conversions")
(include-book "case-folding")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ identifier-case-closure
  :parents (unicode)
  :short "The closure of the default identifiers under the case operations
          [UAX #31, Section 5.1.3, Figure 6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UAX #31, Section 5.1.3] says that identifiers are closed
     under the case operations:
     if a string S is an identifier, so are
     toLowercase(S), toUppercase(S) and the case folding of S.
     Here an identifier is a default identifier,
     of the properties @('XID_Start') and @('XID_Continue')
     (see @(tsee xid-identifier-p)),
     the case conversions are those of @(see case-conversions),
     and the case folding is that of @(see case-folding), full or simple.
     The three implications of Figure 6 are theorems,
     for every supported version:
     see @(see identifier-case-closure-theorems).")
   (xdoc::p
    "[UAX #31] adds that there is one exception,
     U+0345 COMBINING GREEK YPOGEGRAMMENI at the start of S:
     it does not have @('XID_Start'),
     and its uppercase and its case folding,
     which are U+0399 GREEK CAPITAL LETTER IOTA
     and U+03B9 GREEK SMALL LETTER IOTA, have it.
     That is an exception to the implications the other way round:
     a string that starts with U+0345 is not an identifier,
     so the implications of the figure say nothing of it,
     and they hold with no exception.
     U+0345 is the only code point of this kind:
     see @(see identifier-case-closure-converse).")
   (xdoc::p
    "The closure under the Normalization Forms
     [UAX #31, Section 5.1.3, Figure 5]
     is in @(see identifier-closure)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-case-closure-theorems
  :short "The lowercase, the uppercase and the case folding
          of a default identifier are default identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each code point that has @('XID_Continue'),
     the code points of its lowercase mapping, of its uppercase mapping
     and of its case folding have @('XID_Continue');
     if it has @('XID_Start'), the first code point of each has it too.
     The same holds for the lowercase mapping
     that @('SpecialCasing.txt') gives for the context @('Final_Sigma').
     This is checked on every code point, for each version,
     and the theorems about strings follow from it."))

  (local
   (define closure-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((lower (lowercase-mapping cp ver))
          (upper (uppercase-mapping cp ver))
          (fold (full-case-folding cp ver))
          (simple (simple-case-folding cp ver))
          (casing? (special-casing-map-lookup
                    cp (final-sigma-special-casings ver)))
          (sigma (and casing? (special-casing->lower casing?))))
       (and (or (not (xid-continue-p cp ver))
                (and (xid-continue-listp lower ver)
                     (xid-continue-listp upper ver)
                     (xid-continue-listp fold ver)
                     (xid-continue-p simple ver)
                     (or (not casing?)
                         (xid-continue-listp sigma ver))))
            (or (not (xid-start-p cp ver))
                (and (xid-identifier-p lower ver)
                     (xid-identifier-p upper ver)
                     (xid-identifier-p fold ver)
                     (xid-start-p simple ver)
                     (or (not casing?)
                         (xid-identifier-p sigma ver))))))
     :hooks nil))

  (local
   (std::deflist closure-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (closure-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel closure-ok-listp-of-all-code-points
    (closure-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable closure-ok-listp-of-cons)

  (defrulel closure-ok-holds
    (closure-ok cp ver)
    :rule-classes nil
    :use (:instance closure-ok-when-member-equal-of-closure-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable closure-ok)

  ;; The code points.

  (defrule xid-continue-listp-of-case-mappings
    (implies (xid-continue-p cp ver)
             (and (xid-continue-listp (lowercase-mapping cp ver) ver)
                  (xid-continue-listp (uppercase-mapping cp ver) ver)
                  (xid-continue-listp (full-case-folding cp ver) ver)
                  (xid-continue-p (simple-case-folding cp ver) ver)))
    :enable closure-ok
    :use closure-ok-holds)

  (defrule xid-identifier-p-of-case-mappings
    (implies (xid-start-p cp ver)
             (and (xid-identifier-p (lowercase-mapping cp ver) ver)
                  (xid-identifier-p (uppercase-mapping cp ver) ver)
                  (xid-identifier-p (full-case-folding cp ver) ver)
                  (xid-start-p (simple-case-folding cp ver) ver)))
    :enable closure-ok
    :use closure-ok-holds)

  (defrule xid-continue-listp-of-lowercase-mapping-in-context
    (implies (xid-continue-p cp ver)
             (xid-continue-listp
              (lowercase-mapping-in-context cp before after ver) ver))
    :enable (lowercase-mapping-in-context
             closure-ok)
    :use closure-ok-holds)

  (defrule xid-identifier-p-of-lowercase-mapping-in-context
    (implies (xid-start-p cp ver)
             (xid-identifier-p
              (lowercase-mapping-in-context cp before after ver) ver))
    :enable (lowercase-mapping-in-context
             closure-ok)
    :use closure-ok-holds)

  ;; The strings.

  (defrule xid-continue-listp-of-to-uppercase
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (to-uppercase cps ver) ver))
    :induct (to-uppercase cps ver)
    :enable to-uppercase)

  (defrule xid-identifier-p-of-to-uppercase
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (to-uppercase cps ver) ver))
    :enable xid-identifier-p
    :expand (to-uppercase cps ver)
    :disable xid-identifier-p-of-case-mappings
    :use (:instance xid-identifier-p-of-case-mappings (cp (car cps))))

  (defrule xid-continue-listp-of-to-lowercase-from
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (to-lowercase-from before cps ver) ver))
    :induct (to-lowercase-from before cps ver)
    :enable to-lowercase-from)

  (defrule xid-continue-listp-of-to-lowercase
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (to-lowercase cps ver) ver))
    :enable to-lowercase)

  (defrule xid-identifier-p-of-to-lowercase
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (to-lowercase cps ver) ver))
    :enable (xid-identifier-p
             to-lowercase)
    :expand (to-lowercase-from nil cps ver)
    :disable xid-identifier-p-of-lowercase-mapping-in-context
    :use (:instance xid-identifier-p-of-lowercase-mapping-in-context
                    (cp (car cps))
                    (before nil)
                    (after (cdr cps))))

  (defrule xid-continue-listp-of-to-casefold
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (to-casefold cps ver) ver))
    :induct (to-casefold cps ver)
    :enable to-casefold)

  (defrule xid-identifier-p-of-to-casefold
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (to-casefold cps ver) ver))
    :enable xid-identifier-p
    :expand (to-casefold cps ver)
    :disable xid-identifier-p-of-case-mappings
    :use (:instance xid-identifier-p-of-case-mappings (cp (car cps))))

  (defrule xid-continue-listp-of-to-simple-casefold
    (implies (xid-continue-listp cps ver)
             (xid-continue-listp (to-simple-casefold cps ver) ver))
    :induct (to-simple-casefold cps ver)
    :enable to-simple-casefold)

  (defrule xid-identifier-p-of-to-simple-casefold
    (implies (xid-identifier-p cps ver)
             (xid-identifier-p (to-simple-casefold cps ver) ver))
    :enable xid-identifier-p
    :expand (to-simple-casefold cps ver)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection identifier-case-closure-converse
  :short "U+0345 is the only code point without @('XID_Start')
          whose uppercase or case folding starts an identifier."
  :long
  (xdoc::topstring
   (xdoc::p
    "For every code point other than
     U+0345 COMBINING GREEK YPOGEGRAMMENI,
     the uppercase mapping is a default identifier
     only if the code point has @('XID_Start'),
     and it is the same for the case folding, full or simple.
     For the lowercase mapping there is no exception.
     A code point whose mapping is made of code points
     that have @('XID_Continue') has that property itself,
     for the three mappings and with no exception.")
   (xdoc::p
    "So the list that consists of U+0345 is not a default identifier,
     and its uppercase and its case folding are:
     this is the case that [UAX #31, Section 5.1.3] describes.
     U+0345 has @('XID_Continue').")
   (xdoc::p
    "This is checked on every code point, for each version."))

  (local
   (define converse-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((cp (code-point-fix cp))
          (lower (lowercase-mapping cp ver))
          (upper (uppercase-mapping cp ver))
          (fold (full-case-folding cp ver))
          (simple (simple-case-folding cp ver)))
       (and (or (xid-continue-p cp ver)
                (and (not (xid-continue-listp lower ver))
                     (not (xid-continue-listp upper ver))
                     (not (xid-continue-listp fold ver))
                     (not (xid-continue-p simple ver))))
            (or (xid-start-p cp ver)
                (and (not (xid-identifier-p lower ver))
                     (or (equal cp #x0345)
                         (and (not (xid-identifier-p upper ver))
                              (not (xid-identifier-p fold ver))
                              (not (xid-start-p simple ver))))))))
     :hooks nil))

  (local
   (std::deflist converse-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (converse-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel converse-ok-listp-of-all-code-points
    (converse-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable converse-ok-listp-of-cons)

  (defrulel converse-ok-holds
    (implies (code-point-p cp)
             (converse-ok cp ver))
    :rule-classes nil
    :use (:instance converse-ok-when-member-equal-of-converse-ok-listp
                    (acl2::a cp)
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable converse-ok)

  (defrulel xid-continue-p-when-of-case-mapping-when-code-point-p
    (implies (and (code-point-p cp)
                  (or (xid-continue-listp (lowercase-mapping cp ver) ver)
                      (xid-continue-listp (uppercase-mapping cp ver) ver)
                      (xid-continue-listp (full-case-folding cp ver) ver)
                      (xid-continue-p (simple-case-folding cp ver) ver)))
             (xid-continue-p cp ver))
    :rule-classes nil
    :enable converse-ok
    :use converse-ok-holds)

  (defruled xid-continue-p-when-xid-continue-listp-of-case-mapping
    (implies (or (xid-continue-listp (lowercase-mapping cp ver) ver)
                 (xid-continue-listp (uppercase-mapping cp ver) ver)
                 (xid-continue-listp (full-case-folding cp ver) ver)
                 (xid-continue-p (simple-case-folding cp ver) ver))
             (xid-continue-p cp ver))
    :use (:instance xid-continue-p-when-of-case-mapping-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel xid-start-p-when-of-case-mapping-when-code-point-p
    (implies (and (code-point-p cp)
                  (or (xid-identifier-p (lowercase-mapping cp ver) ver)
                      (and (not (equal cp #x0345))
                           (or (xid-identifier-p (uppercase-mapping cp ver)
                                                 ver)
                               (xid-identifier-p (full-case-folding cp ver)
                                                 ver)
                               (xid-start-p (simple-case-folding cp ver)
                                            ver)))))
             (xid-start-p cp ver))
    :rule-classes nil
    :enable converse-ok
    :use converse-ok-holds)

  (defruled xid-start-p-when-xid-identifier-p-of-case-mapping
    (implies (or (xid-identifier-p (lowercase-mapping cp ver) ver)
                 (and (not (equal (code-point-fix cp) #x0345))
                      (or (xid-identifier-p (uppercase-mapping cp ver) ver)
                          (xid-identifier-p (full-case-folding cp ver) ver)
                          (xid-start-p (simple-case-folding cp ver) ver))))
             (xid-start-p cp ver))
    :use (:instance xid-start-p-when-of-case-mapping-when-code-point-p
                    (cp (code-point-fix cp))))

  (defrulel identifier-case-closure-of-u+0345-example-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (not (xid-identifier-p '(#x0345) ver))
           (xid-continue-p #x0345 ver)
           (equal (to-uppercase '(#x0345) ver) '(#x0399))
           (xid-identifier-p '(#x0399) ver)
           (equal (to-casefold '(#x0345) ver) '(#x03B9))
           (equal (to-simple-casefold '(#x0345) ver) '(#x03B9))
           (xid-identifier-p '(#x03B9) ver)
           (equal (to-lowercase '(#x0345) ver) '(#x0345))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule identifier-case-closure-of-u+0345-example
    (and (not (xid-identifier-p '(#x0345) ver))
         (xid-continue-p #x0345 ver)
         (equal (to-uppercase '(#x0345) ver) '(#x0399))
         (xid-identifier-p '(#x0399) ver)
         (equal (to-casefold '(#x0345) ver) '(#x03B9))
         (equal (to-simple-casefold '(#x0345) ver) '(#x03B9))
         (xid-identifier-p '(#x03B9) ver)
         (equal (to-lowercase '(#x0345) ver) '(#x0345)))
    :rule-classes nil
    :use identifier-case-closure-of-u+0345-example-at-version-fix))
