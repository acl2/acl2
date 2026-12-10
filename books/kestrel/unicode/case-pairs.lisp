; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "case-mappings")
(include-book "general-category")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-pairs
  :parents (case-mappings)
  :short "Case pairs, and their stability."
  :long
  (xdoc::topstring
   (xdoc::p
    "Two characters form a case pair
     when each is the other in the other case:
     the first is the full uppercase of the second,
     and the second is the full lowercase of the first
     [Stability, Case Pair Stability].
     U+0041 LATIN CAPITAL LETTER A
     and U+0061 LATIN SMALL LETTER A form a case pair.
     U+1E9E LATIN CAPITAL LETTER SHARP S
     and U+00DF LATIN SMALL LETTER SHARP S do not:
     the lowercase of the first is the second,
     and the uppercase of the second is two letters S.")
   (xdoc::p
    "The Unicode Standard promises
     that two characters that form a case pair in a version
     form one in every later version,
     and that two characters that are assigned in a version
     and do not form a case pair there
     never form one later.
     A character that is added in a later version
     can form a case pair with a character that was assigned before:
     Unicode 18.0.0 adds U+A7DD LATIN CAPITAL LETTER CLOSED OMEGA,
     which forms a case pair
     with U+0277 LATIN SMALL LETTER CLOSED OMEGA.")
   (xdoc::p
    "@(tsee case-pair-p) is the definition,
     and @(see case-pair-stability) has the promise,
     as a theorem about the supported versions."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define case-pair-p ((upper code-point-p)
                     (lower code-point-p)
                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if two code points form a case pair,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if they are two different assigned code points,
     the @('Uppercase_Mapping') of the second is the first alone,
     and the @('Lowercase_Mapping') of the first is the second alone
     [Stability, Case Pair Stability].
     See @(tsee uppercase-mapping) and @(tsee lowercase-mapping),
     which are the full case mappings."))
  (b* ((upper (code-point-fix upper))
       (lower (code-point-fix lower)))
    (and (not (equal upper lower))
         (assigned-p upper ver)
         (assigned-p lower ver)
         (equal (uppercase-mapping lower ver) (list upper))
         (equal (lowercase-mapping upper ver) (list lower))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection case-pair-stability
  :short "Two code points that are assigned in a version of Unicode
          form a case pair in a later version
          exactly when they form one in that version."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is [Stability, Case Pair Stability],
     as a theorem about the supported versions,
     in the order of @(tsee version<=).
     There are too many pairs of code points to check each,
     so we check the code points:
     a code point forms a case pair, as its first member,
     with at most one code point,
     the one that its @('Lowercase_Mapping') gives.
     For each pair of versions and each code point
     that is assigned in the earlier version,
     that partner is the same in the two versions,
     or the code point has none in the earlier version
     and one in the later version that is not assigned in the earlier.
     So adding a version checks the promise for that version.")
   (xdoc::p
    "The rule is disabled by default:
     it has a version in its hypotheses
     that is not in its left side.
     The last theorem has examples:
     the pair of the letters A;
     the sharp S, which is not a pair;
     and two pairs that later versions add
     for a small letter that was assigned before,
     U+A7D2 LATIN CAPITAL LETTER DOUBLE THORN in Unicode 17.0.0
     and U+A7DD LATIN CAPITAL LETTER CLOSED OMEGA in 18.0.0."))

  ;; The code point that forms a case pair with a given code point
  ;; as the first member, or NIL.

  (local
   (define case-partner ((cp code-point-p) (ver versionp))
     :returns (lower? code-point-option-p)
     (b* ((cp (code-point-fix cp))
          (mapping (lowercase-mapping cp ver)))
       (and (consp mapping)
            (case-pair-p cp (car mapping) ver)
            (code-point-fix (car mapping))))
     :hooks (:fix)

     ///

     (defruled case-pair-p-in-terms-of-case-partner
       (equal (case-pair-p upper lower ver)
              (equal (case-partner upper ver)
                     (code-point-fix lower)))
       :enable case-pair-p)))

  (local
   (define pair-ok ((cp code-point-p) (ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (b* ((partner1 (case-partner cp ver1))
          (partner2 (case-partner cp ver2)))
       (or (not (version<= ver1 ver2))
           (not (assigned-p cp ver1))
           (equal partner2 partner1)
           (and partner2
                (not partner1)
                (not (assigned-p partner2 ver1)))))
     :hooks nil))

  (local
   (std::deflist pair-ok-listp (x ver1 ver2)
     :guard (and (code-point-listp x)
                 (versionp ver1)
                 (versionp ver2))
     (pair-ok x ver1 ver2)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel pair-ok-listp-of-all-code-points
    (pair-ok-listp (all-code-points) (version-fix ver1) (version-fix ver2))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable pair-ok-listp-of-cons)

  (defrulel pair-ok-holds
    (pair-ok cp ver1 ver2)
    :rule-classes nil
    :use (:instance pair-ok-when-member-equal-of-pair-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver1 (version-fix ver1))
                    (ver2 (version-fix ver2)))
    :enable pair-ok)

  (defruled case-pair-p-of-later-version
    (implies (and (version<= ver1 ver2)
                  (assigned-p upper ver1)
                  (assigned-p lower ver1))
             (equal (case-pair-p upper lower ver2)
                    (case-pair-p upper lower ver1)))
    :enable (case-pair-p-in-terms-of-case-partner
             pair-ok)
    :use (:instance pair-ok-holds (cp upper)))

  (defrulel case-pair-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (case-pair-p #x0041 #x0061 ver)
           (not (case-pair-p #x1E9E #x00DF ver))
           (equal (case-pair-p #xA7D2 #xA7D3 ver)
                  (version<= (version-v17.0.0) ver))
           (equal (case-pair-p #xA7DD #x0277 ver)
                  (version<= (version-v18.0.0) ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule case-pair-examples
    (and (case-pair-p #x0041 #x0061 ver)
         (not (case-pair-p #x1E9E #x00DF ver))
         (equal (case-pair-p #xA7D2 #xA7D3 ver)
                (version<= (version-v17.0.0) ver))
         (equal (case-pair-p #xA7DD #x0277 ver)
                (version<= (version-v18.0.0) ver)))
    :rule-classes nil
    :use case-pair-examples-at-version-fix))
