; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "confusables")
(include-book "identifier-status")
(include-book "scripts")

(include-book "range-operations")

(include-book "std/util/define-sk" :dir :system)

(local (include-book "kestrel/data/tmap/top" :dir :system))
(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ potential-mixed-script-confusables
  :parents (unicode nonstandard-definitions)
  :short "The characters that [unicode-security]
          calls potential mixed-script confusables."
  :long
  (xdoc::topstring
   (xdoc::p
    "The library "
    (xdoc::ahref "https://github.com/unicode-rs/unicode-security"
                 "@('unicode-security')")
    " [unicode-security] tests whether a character is
     a potential mixed-script confusable.
     Unicode does not define these characters:
     the library computes the set of them,
     when it generates its tables,
     from three properties of characters:
     the prototype (see @(see confusables)),
     the @('Identifier_Status') (see @(see identifier-status))
     and the @('Script') (see @(see scripts)).
     Here the set is defined from the same properties by the same rules,
     for each supported version of Unicode.
     For the programs that use the set, see @(see unicode-coverage).")
   (xdoc::p
    "These characters are not the mixed-script confusables
     of [UTS #39, Section 4] (see @(see confusable-kinds)).
     Those are pairs of strings:
     two strings that are confusable
     and whose resolved script sets have no element in common.
     A potential mixed-script confusable is one character,
     of a set that the rules below give.")
   (xdoc::p
    "The rules consider only the allowed characters,
     that is, those whose @('Identifier_Status') is @('Allowed').
     They set apart three values of the @('Script') property:
     @('Zyyy') (@('Common')), the value of characters
     that are used with several scripts, such as the digits;
     @('Zinh') (@('Inherited')), the value of characters
     that take the script of the character before them,
     such as most combining marks;
     and @('Zzzz') (@('Unknown')),
     the value of the code points that have no script,
     such as the code points that are not assigned.
     An allowed character whose @('Script') is not one of these three
     is a potential mixed-script confusable in two cases:")
   (xdoc::ol
    (xdoc::li
     "An allowed character with the same prototype
      has another @('Script'), which can be one of the three.
      For example, U+0061 LATIN SMALL LETTER A,
      U+03B1 GREEK SMALL LETTER ALPHA
      and U+0430 CYRILLIC SMALL LETTER A
      have the prototype U+0061,
      so the three are potential mixed-script confusables.")
    (xdoc::li
     "The prototype of the character has two or more characters,
      all of them allowed;
      the @('Script') of the character
      is not the @('Script') of any of them;
      and their scripts are one script,
      or two scripts of which at least one is one of the three.
      For example, the prototype of
      U+042B CYRILLIC CAPITAL LETTER YERU
      is U+0062 LATIN SMALL LETTER B, U+006C LATIN SMALL LETTER L,
      so U+042B is a potential mixed-script confusable."))
   (xdoc::p
    "For example, U+0044 LATIN CAPITAL LETTER D is not
     a potential mixed-script confusable:
     no other allowed character has its prototype,
     which is U+0044 itself.")
   (xdoc::p
    "The rules of the library do not decide every allowed character
     whose @('Script') is not one of the three
     and whose prototype has two or more characters, all allowed:
     they do not decide when the @('Script') of the character
     is not the @('Script') of any character of the prototype,
     and the scripts of these are
     two scripts that are not among the three,
     or three or more scripts.
     The generator of the library leaves such a character out of the set,
     unless the first case puts it in,
     and so does the definition here.
     In Unicode 17.0.0 and 18.0.0 there are two such characters:
     U+0A07 GURMUKHI LETTER I,
     whose prototype has characters of the scripts
     @('Deva') (@('Devanagari')) and @('Beng') (@('Bengali')),
     and U+10D7 GEORGIAN LETTER TAN,
     whose prototype has characters of the scripts
     @('Latn') (@('Latin')) and @('Mymr') (@('Myanmar')).
     U+10D7 is a potential mixed-script confusable by the first case,
     because U+1010 MYANMAR LETTER TA has the same prototype;
     U+0A07 is not one.")
   (xdoc::p
    "The set is computed from the rules when this book is certified,
     and kept as a list of ranges for each version:
     see @(tsee potential-mixed-script-confusable-ranges).
     A theorem says that the set is the one that the rules give:
     see @(see potential-mixed-script-confusable-rules).
     The set has 418 characters in Unicode 16.0.0,
     458 in Unicode 17.0.0 and 488 in Unicode 18.0.0.
     For Unicode 16.0.0 and 18.0.0,
     the sets are those of the tables
     of versions 0.1.2 and 0.1.3 of the library,
     which are for those versions of Unicode."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define common-inherited-or-unknown-script-p ((script script-p))
  :returns (yes/no booleanp)
  :short "Check if a value of the @('Script') property is
          @('Zyyy') (@('Common')), @('Zinh') (@('Inherited'))
          or @('Zzzz') (@('Unknown'))."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules for the potential mixed-script confusables
     set these three values apart."))
  (b* ((script (script-fix script)))
    (or (equal script (script-common))
        (equal script (script-inherited))
        (equal script (script-unknown))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::define-sk same-prototype-other-script-p ((cp code-point-p)
                                              (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if an allowed code point
          with the same prototype as a code point
          has another @('Script'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first case of the rules of [unicode-security]:
     see @(see potential-mixed-script-confusables).
     The other code point is allowed, that is,
     its @('Identifier_Status') is @('Allowed'),
     and its @('Script') can be
     @('Common'), @('Inherited') or @('Unknown').")
   (xdoc::p
    "This predicate is not executable, because of the quantifier.
     The theorem @('potential-mixed-script-confusable-p-in-terms-of-rules')
     relates it to @(tsee potential-mixed-script-confusable-p),
     which is executable."))
  (exists (cp2)
          (and (code-point-p cp2)
               (identifier-allowed-p cp2 ver)
               (equal (prototype cp2 ver)
                      (prototype cp ver))
               (not (equal (code-point-script cp2 ver)
                           (code-point-script cp ver))))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist identifier-allowed-listp (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if the @('Identifier_Status') of every code point of a list
          is @('Allowed'), in a version of Unicode."
  (identifier-allowed-p x ver)

  ///

  (fty::deffixequiv identifier-allowed-listp
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (identifier-allowed-listp x ver)
             :in-theory (enable identifier-allowed-listp)))))

;;;;;;;;;;;;;;;;;;;;

(define code-point-list-scripts ((cps code-point-listp) (ver versionp))
  :returns (scripts script-listp)
  :short "The @('Script') values of the code points of a list,
          each once, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The values are in the order in which they last occur in the list."))
  (b* (((when (endp cps)) nil)
       (script (code-point-script (car cps) ver))
       (scripts (code-point-list-scripts (cdr cps) ver)))
    (if (member-equal script scripts)
        scripts
      (cons script scripts)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define prototype-in-other-scripts-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is in the second case
          of the rules of the potential mixed-script confusables
          [unicode-security], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is: the prototype of the code point
     has two or more code points,
     whose @('Identifier_Status') is @('Allowed');
     the @('Script') of the code point
     is not the @('Script') of any of them;
     and their scripts are one script,
     or two scripts of which at least one is
     @('Common'), @('Inherited') or @('Unknown')
     (see @(tsee common-inherited-or-unknown-script-p)).
     The rules are in @(see potential-mixed-script-confusables)."))
  (b* ((proto (prototype cp ver))
       (script (code-point-script cp ver))
       (scripts (code-point-list-scripts proto ver)))
    (and (consp (cdr proto))
         (identifier-allowed-listp proto ver)
         (not (member-equal script scripts))
         (or (equal (len scripts) 1)
             (and (equal (len scripts) 2)
                  (or (common-inherited-or-unknown-script-p (first scripts))
                      (common-inherited-or-unknown-script-p
                       (second scripts)))))))
  :guard-hints (("Goal" :in-theory (enable len)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The computation of the set, for each version, when the book is certified.
; The classes of a version map each prototype
; to an alist from the scripts of the allowed code points
; that have that prototype
; to one of those code points.
; The theorems of POTENTIAL-MIXED-SCRIPT-CONFUSABLE-RULES
; check the result on every code point.

(local
 (define class-has-script-p ((script script-p) class)
   :returns (yes/no booleanp)
   (cond ((atom class) nil)
         ((and (consp (car class))
               (equal (caar class) script))
          t)
         (t (class-has-script-p script (cdr class))))
   :hooks nil))

(local
 (define other-script-entry ((script script-p) class)
   (cond ((atom class) nil)
         ((and (consp (car class))
               (not (equal (caar class) script)))
          (car class))
         (t (other-script-entry script (cdr class))))
   :hooks nil))

(local
 (define add-to-prototype-classes ((cps code-point-listp)
                                   (classes tmap::mapp)
                                   (ver versionp))
   :returns (new-classes tmap::mapp)
   (b* (((when (endp cps)) (tmap::fix classes))
        (cp (code-point-fix (car cps)))
        ((unless (identifier-allowed-p cp ver))
         (add-to-prototype-classes (cdr cps) classes ver))
        (proto (prototype cp ver))
        (script (code-point-script cp ver))
        (class (tmap::lookup proto classes))
        (classes (if (class-has-script-p script class)
                     classes
                   (tmap::update proto
                                 (cons (cons script cp) class)
                                 classes))))
     (add-to-prototype-classes (cdr cps) classes ver))
   :hooks nil

   ///

   (fty::deffixequiv add-to-prototype-classes
     :args ((ver versionp))
     :hints (("Goal"
              :induct (add-to-prototype-classes cps classes ver)
              :in-theory (enable add-to-prototype-classes))))))

(local
 (define prototype-classes ((ver versionp))
   :returns (classes tmap::mapp)
   (add-to-prototype-classes (all-code-points) (tmap::empty) ver)
   :hooks (:fix)))

(local
 (define rules-hold-p ((cp code-point-p)
                       (classes tmap::mapp)
                       (ver versionp))
   :returns (yes/no booleanp)
   (b* ((script (code-point-script cp ver)))
     (and (identifier-allowed-p cp ver)
          (not (common-inherited-or-unknown-script-p script))
          (or (consp (other-script-entry
                      script
                      (tmap::lookup (prototype cp ver) classes)))
              (prototype-in-other-scripts-p cp ver))))
   :hooks nil))

(local
 (define rules-code-points ((cps code-point-listp)
                            (classes tmap::mapp)
                            (ver versionp)
                            (acc code-point-listp))
   ;; The code points of CPS that the rules give, in reverse, before ACC.
   :returns (new-acc code-point-listp)
   (b* (((when (endp cps)) (code-point-list-fix acc))
        (acc (if (rules-hold-p (car cps) classes ver)
                 (cons (code-point-fix (car cps)) acc)
               acc)))
     (rules-code-points (cdr cps) classes ver acc))
   :hooks nil))

(local
 (defun code-points-to-ranges (cps acc)
   ;; The ranges of the code points CPS, which are in increasing order,
   ;; in reverse, before ACC.
   (declare (xargs :mode :program))
   (cond ((endp cps) acc)
         ((and (consp acc)
               (equal (car cps) (1+ (range->max (car acc)))))
          (code-points-to-ranges (cdr cps)
                                 (cons (range (range->min (car acc))
                                              (car cps))
                                       (cdr acc))))
         (t (code-points-to-ranges (cdr cps)
                                   (cons (range (car cps) (car cps))
                                         acc))))))

(local
 (defun potential-mixed-script-confusable-ranges-event (name ver)
   (declare (xargs :mode :program))
   (b* ((classes (prototype-classes ver))
        (cps (reverse (rules-code-points (all-code-points) classes ver nil)))
        (ranges (reverse (code-points-to-ranges cps nil))))
     `(defconst ,name ',ranges))))

(local (comp t)) ; Compile the range builders before traversing all code points in GCL.

(make-event
 (potential-mixed-script-confusable-ranges-event
  '*potential-mixed-script-confusable-ranges-v16.0.0*
  (version-v16.0.0)))

(make-event
 (potential-mixed-script-confusable-ranges-event
  '*potential-mixed-script-confusable-ranges-v17.0.0*
  (version-v17.0.0)))

(make-event
 (potential-mixed-script-confusable-ranges-event
  '*potential-mixed-script-confusable-ranges-v18.0.0*
  (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define potential-mixed-script-confusable-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the potential mixed-script confusables
          [unicode-security], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The ranges are in normal form (see @(tsee ranges-normalized-p)).
     They are computed from the rules
     (see @(see potential-mixed-script-confusables))
     when this book is certified,
     and kept in the certificate;
     the theorem @('potential-mixed-script-confusable-p-in-terms-of-rules')
     says that they have the code points that the rules give."))
  (version-case ver
                :v16.0.0 *potential-mixed-script-confusable-ranges-v16.0.0*
                :v17.0.0 *potential-mixed-script-confusable-ranges-v17.0.0*
                :v18.0.0 *potential-mixed-script-confusable-ranges-v18.0.0*)
  :hooks (:fix)

  ///

  (defrule ranges-normalized-p-of-potential-mixed-script-confusable-ranges
    (ranges-normalized-p (potential-mixed-script-confusable-ranges ver))
    :enable potential-mixed-script-confusable-ranges))

;;;;;;;;;;;;;;;;;;;;

(def-range-tree potential-mixed-script-confusable-tree
  :ranges (potential-mixed-script-confusable-ranges ver)
  :enable (potential-mixed-script-confusable-ranges)
  :short "The search tree of the ranges
          of the potential mixed-script confusables [unicode-security],
          in a version of Unicode.")

;;;;;;;;;;;;;;;;;;;;

(define potential-mixed-script-confusable-p ((cp code-point-p)
                                             (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is a potential mixed-script confusable
          [unicode-security], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see potential-mixed-script-confusables)
     for what this means.
     The theorem @('potential-mixed-script-confusable-p-in-terms-of-rules')
     says that this holds for the code points that the rules give."))
  (mbe :logic (code-point-in-ranges-p
               cp (potential-mixed-script-confusable-ranges ver))
       :exec (code-point-in-range-tree-p
              cp (potential-mixed-script-confusable-tree ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection potential-mixed-script-confusable-rules
  :short "The potential mixed-script confusables
          are the code points that the rules give."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorem
     @('potential-mixed-script-confusable-p-in-terms-of-rules')
     says that a code point is a potential mixed-script confusable
     exactly when it is allowed, its @('Script') is not
     @('Common'), @('Inherited') or @('Unknown'),
     and one of the two cases of the rules holds
     (see @(see potential-mixed-script-confusables)).
     It is proved by checking, on every code point, for each version,
     that the ranges of @(tsee potential-mixed-script-confusable-ranges)
     have the code point exactly when the rules say so;
     the first case is checked with a map,
     computed for the check,
     from each prototype to the scripts
     of the allowed code points that have it.
     So adding a version checks the ranges of that version."))

  (local
   (define rules-ok ((cp code-point-p)
                     (classes tmap::mapp)
                     (ver versionp))
     :returns (yes/no booleanp)
     (b* ((in (potential-mixed-script-confusable-p cp ver))
          ((unless (identifier-allowed-p cp ver)) (not in))
          (proto (prototype cp ver))
          (script (code-point-script cp ver))
          (class (tmap::lookup proto classes))
          (other (cdr (other-script-entry script class))))
       (and (class-has-script-p script class)
            (equal in (rules-hold-p cp classes ver))
            (or (not in)
                (prototype-in-other-scripts-p cp ver)
                (and (code-point-p other)
                     (identifier-allowed-p other ver)
                     (equal (prototype other ver) proto)
                     (not (equal (code-point-script other ver) script))))))
     :hooks nil))

  (local
   (std::deflist rules-ok-listp (x classes ver)
     :guard (and (code-point-listp x)
                 (tmap::mapp classes)
                 (versionp ver))
     (rules-ok x classes ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel rules-ok-listp-of-all-code-points
    (rules-ok-listp (all-code-points)
                    (prototype-classes (version-fix ver))
                    (version-fix ver))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable rules-ok-listp-of-cons)

  (defrulel rules-ok-holds
    (rules-ok cp (prototype-classes ver) ver)
    :rule-classes nil
    :use (rules-ok-listp-of-all-code-points
          (:instance rules-ok-when-member-equal-of-rules-ok-listp
                     (acl2::a (code-point-fix cp))
                     (x (all-code-points))
                     (classes (prototype-classes (version-fix ver)))
                     (ver (version-fix ver))))
    :enable (rules-ok
             rules-hold-p)
    :disable (rules-ok-when-member-equal-of-rules-ok-listp
              rules-ok-listp-when-subsetp-equal))

  (defrulel consp-of-other-script-entry
    (implies (and (class-has-script-p script2 class)
                  (not (equal script2 script)))
             (consp (other-script-entry script class)))
    :induct t
    :enable (class-has-script-p
             other-script-entry))

  (defrulel consp-of-other-script-entry-of-prototype-classes
    (implies (and (identifier-allowed-p cp2 ver)
                  (equal (prototype cp2 ver) proto)
                  (not (equal (code-point-script cp2 ver) script)))
             (consp (other-script-entry
                     script
                     (tmap::lookup proto (prototype-classes ver)))))
    :use (:instance rules-ok-holds (cp cp2))
    :enable rules-ok)

  (defrulel rules-when-potential-mixed-script-confusable-p
    (implies (potential-mixed-script-confusable-p cp ver)
             (and (identifier-allowed-p cp ver)
                  (not (common-inherited-or-unknown-script-p
                        (code-point-script cp ver)))
                  (or (same-prototype-other-script-p cp ver)
                      (prototype-in-other-scripts-p cp ver))))
    :rule-classes nil
    :use (rules-ok-holds
          (:instance same-prototype-other-script-p-suff
                     (cp2 (cdr (other-script-entry
                                (code-point-script cp ver)
                                (tmap::lookup (prototype cp ver)
                                              (prototype-classes ver)))))))
    :enable (rules-ok
             rules-hold-p))

  (defrulel potential-mixed-script-confusable-p-when-rules
    (implies (and (identifier-allowed-p cp ver)
                  (not (common-inherited-or-unknown-script-p
                        (code-point-script cp ver)))
                  (or (same-prototype-other-script-p cp ver)
                      (prototype-in-other-scripts-p cp ver)))
             (potential-mixed-script-confusable-p cp ver))
    :use rules-ok-holds
    :enable (rules-ok
             rules-hold-p
             same-prototype-other-script-p))

  (defruled potential-mixed-script-confusable-p-in-terms-of-rules
    (equal (potential-mixed-script-confusable-p cp ver)
           (and (identifier-allowed-p cp ver)
                (not (common-inherited-or-unknown-script-p
                      (code-point-script cp ver)))
                (or (same-prototype-other-script-p cp ver)
                    (prototype-in-other-scripts-p cp ver))))
    :use rules-when-potential-mixed-script-confusable-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection potential-mixed-script-confusable-examples
  :short "Examples of potential mixed-script confusables."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the examples of
     @(see potential-mixed-script-confusables),
     in every supported version,
     and the sizes of the sets."))

  (defrulel potential-mixed-script-confusable-examples-at-version-fix
    (and (potential-mixed-script-confusable-p #x0061 (version-fix ver))
         (potential-mixed-script-confusable-p #x03B1 (version-fix ver))
         (potential-mixed-script-confusable-p #x0430 (version-fix ver))
         (potential-mixed-script-confusable-p #x042B (version-fix ver))
         (not (prototype-in-other-scripts-p #x0430 (version-fix ver)))
         (prototype-in-other-scripts-p #x042B (version-fix ver))
         (not (potential-mixed-script-confusable-p #x0044 (version-fix ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule potential-mixed-script-confusable-examples
    (and (potential-mixed-script-confusable-p #x0061 ver)
         (potential-mixed-script-confusable-p #x03B1 ver)
         (potential-mixed-script-confusable-p #x0430 ver)
         (potential-mixed-script-confusable-p #x042B ver)
         (not (prototype-in-other-scripts-p #x0430 ver))
         (prototype-in-other-scripts-p #x042B ver)
         (not (potential-mixed-script-confusable-p #x0044 ver)))
    :rule-classes nil
    :use potential-mixed-script-confusable-examples-at-version-fix)

  (assert-event
   (and (equal (range-list-size (potential-mixed-script-confusable-ranges
                                 (version-v16.0.0)))
               418)
        (equal (range-list-size (potential-mixed-script-confusable-ranges
                                 (version-v17.0.0)))
               458)
        (equal (range-list-size (potential-mixed-script-confusable-ranges
                                 (version-v18.0.0)))
               488))))
