; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "confusing-chunks")

(local (include-book "normalization-members"))
(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ visibly-mixed-script-chunks
  :parents (confusing-identifier-chunks)
  :short "A condition that can be evaluated
          and that is enough for an identifier chunk
          to be visibly mixed-script."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier chunk X whose restriction level
     is greater than Highly Restrictive
     is visibly mixed-script when no string Y satisfies
     the conditions (a) to (d) of [UTS #55, Section 5.1.2.2]
     (see @(see confusing-identifier-chunks)).
     That is a statement about every string,
     so @(tsee visibly-mixed-script-chunk-p) is not executable.
     Here is a condition on X that is executable
     and from which the statement follows:
     @(tsee chunk-scripts-blocked-p).")
   (xdoc::p
    "Suppose that a string Y satisfies the four conditions for X.")
   (xdoc::ul
    (xdoc::li
     "By (b), the resolved script set of Y has an element.
      By (c), that element is a script S that is
      in the @('Script_Extensions') of a character of X.
      It is in the augmented script set of every character of Y,
      because the resolved script set is their intersection.
      And S does not come with
      a writing system that uses several scripts,
      or that writing system would be in the resolved script set too,
      against (c): see @(see scripts-with-writing-systems).")
    (xdoc::li
     "By (d), a string that is canonically equivalent to Y
      has only allowed characters.
      So every code point of the canonical decomposition
      of a character of Y
      is in the canonical decomposition of an allowed character,
      and satisfies @(tsee allowed-decomposition-p):
      see @(see general-security-profile-necessary-condition).")
    (xdoc::li
     "By (a), Y and X have the same bidirectional skeleton.
      Every code point of the skeleton of Y
      is in the internal skeleton of a character of Y
      or of the mirroring glyph of one:
      see @(see internal-skeleton-members)."))
   (xdoc::p
    "So if, for each script S of the @('Script_Extensions')
     of the characters of X,
     either S comes with a writing system that uses several scripts,
     or some code point of the skeleton of X
     is in the internal skeleton of no character,
     and of no mirroring glyph of a character,
     that has S in its augmented script set
     and whose canonical decomposition has only code points
     that satisfy that predicate,
     then no string Y satisfies the four conditions.
     The second alternative is checked on every code point.")
   (xdoc::p
    "The condition is enough.
     It is not a function that decides:
     it looks at the code points of the skeleton one by one,
     and not at their order or their number,
     and when it does not hold the library says nothing about the chunk
     unless a string that satisfies the four conditions is given.
     It holds for the three chunks that the specification gives
     as visibly mixed-script, in every supported version,
     and from Unicode 18.0.0 on for a chunk
     that the specification gives as confusing:
     see @(see visibly-mixed-script-chunk-examples)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The code points of an internal skeleton, without their order:
;; for each code point of the list that is not default ignorable,
;; the canonical decomposition of its prototype.

(local
 (define skeleton-piece ((cp code-point-p) (ver versionp))
   :returns (piece code-point-listp)
   (if (default-ignorable-p cp ver)
       nil
     (decompose (prototype cp ver) nil ver))
   :hooks (:fix)))

(local
 (define skeleton-pieces ((cps code-point-listp) (ver versionp))
   :returns (pieces code-point-listp :hints (("Goal" :induct t)))
   (if (endp cps)
       nil
     (append (skeleton-piece (car cps) ver)
             (skeleton-pieces (cdr cps) ver)))
   :hooks (:fix)

   ///

   (defrule skeleton-pieces-when-not-consp
     (implies (not (consp cps))
              (equal (skeleton-pieces cps ver)
                     nil)))

   (defrule skeleton-pieces-of-append
     (equal (skeleton-pieces (append cps1 cps2) ver)
            (append (skeleton-pieces cps1 ver)
                    (skeleton-pieces cps2 ver)))
     :induct (len cps1)
     :enable (append len))))

(defrulel decompose-of-replace-by-prototypes-of-remove-default-ignorable
  (equal (decompose (replace-by-prototypes
                     (remove-default-ignorable cps ver)
                     ver)
                    nil
                    ver)
         (skeleton-pieces cps ver))
  :induct (len cps)
  :enable (skeleton-pieces
           skeleton-piece
           remove-default-ignorable
           replace-by-prototypes
           decompose
           len))

(defrulel member-equal-of-skeleton-pieces-of-canonical-order-insert
  (iff (member-equal a (skeleton-pieces
                        (canonical-order-insert cp cps ver1)
                        ver))
       (or (member-equal a (skeleton-piece cp ver))
           (member-equal a (skeleton-pieces cps ver))))
  :induct (canonical-order-insert cp cps ver1)
  :enable (canonical-order-insert
           skeleton-pieces))

(defrulel member-equal-of-skeleton-pieces-of-canonical-order
  (iff (member-equal a (skeleton-pieces (canonical-order cps ver1) ver))
       (member-equal a (skeleton-pieces cps ver)))
  :induct (canonical-order cps ver1)
  :enable (canonical-order
           skeleton-pieces))

(defruledl member-equal-of-internal-skeleton-in-terms-of-skeleton-pieces
  (iff (member-equal a (internal-skeleton cps ver))
       (member-equal a (skeleton-pieces (decompose cps nil ver) ver)))
  :enable (internal-skeleton
           nfd))

;;;;;;;;;;;;;;;;;;;;

(defsection internal-skeleton-members
  :short "The internal skeleton of a list has the code points
          of the internal skeletons of its parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "The internal skeleton of a list is not
     the internal skeletons of its code points one after the other:
     the two steps of Normalization Form D (NFD),
     which is canonical decomposition,
     can move combining marks.
     But moving is all they do.
     So a code point is in the internal skeleton
     of two lists put one after the other
     exactly when it is in the internal skeleton of one of the two."))

  (defruled member-equal-of-internal-skeleton-of-append
    (iff (member-equal a (internal-skeleton (append cps1 cps2) ver))
         (or (member-equal a (internal-skeleton cps1 ver))
             (member-equal a (internal-skeleton cps2 ver))))
    :enable member-equal-of-internal-skeleton-in-terms-of-skeleton-pieces))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define allowed-decomposition-exceptions ((ver versionp))
  :returns (cps code-point-listp)
  :short "The code points that are not allowed,
          that are not conjoining jamo,
          and that the canonical decompositions
          of allowed code points have,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee allowed-decomposition-p).
     In Unicode 16.0.0 they are
     U+01B7 LATIN CAPITAL LETTER EZH,
     U+0292 LATIN SMALL LETTER EZH
     and U+0DDF SINHALA VOWEL SIGN GAYANUKITTA.
     In Unicode 17.0.0 and 18.0.0 they are fifteen combining marks:
     U+0DDF again, and for example U+0313 COMBINING COMMA ABOVE,
     which is in the canonical decomposition of
     U+1FA0 GREEK SMALL LETTER OMEGA WITH PSILI AND YPOGEGRAMMENI,
     an allowed code point.
     The tests of the library have, for each of them,
     an allowed code point whose canonical decomposition has it.
     The theorem of
     @(see general-security-profile-necessary-condition)
     is checked on every code point:
     it fails if a version needs a code point that is not here."))
  (version-case ver
                :v16.0.0 '(#x01B7 #x0292 #x0DDF)
                :v17.0.0 '(#x0313 #x0314 #x032D #x0342 #x0345 #x0653
                           #x09D7 #x0B57 #x0BD7 #x0C56 #x0CD5 #x0CD6
                           #x0DDF #x3099 #x309A)
                :v18.0.0 '(#x0313 #x0314 #x032D #x0342 #x0345 #x0653
                           #x09D7 #x0B57 #x0BD7 #x0C56 #x0CD5 #x0CD6
                           #x0DDF #x3099 #x309A))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define allowed-decomposition-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point is allowed, or is a conjoining jamo,
          or is one of a few more code points
          that the canonical decompositions of allowed code points have,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point is allowed when its @('Identifier_Status')
     is @('Allowed') (see @(tsee identifier-allowed-p)).
     The code points of the canonical decomposition
     of an allowed code point are not all allowed:
     the Hangul syllables are allowed
     and the conjoining jamo that they decompose into are not.
     Every code point of such a decomposition
     satisfies this predicate:
     see @(see general-security-profile-necessary-condition).
     The few more code points are those of
     @(tsee allowed-decomposition-exceptions)."))
  (b* ((cp (code-point-fix cp)))
    (or (identifier-allowed-p cp ver)
        (hangul-l-p cp)
        (hangul-v-p cp)
        (hangul-t-p cp)
        (and (member-equal cp (allowed-decomposition-exceptions ver))
             t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist allowed-decomposition-listp (x ver)
  :guard (and (code-point-listp x)
              (versionp ver))
  :short "Check if every code point of a list
          satisfies @(tsee allowed-decomposition-p),
          in a version of Unicode."
  (allowed-decomposition-p x ver)

  ///

  (fty::deffixequiv allowed-decomposition-listp
    :args ((x code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (allowed-decomposition-listp x ver)
             :in-theory (enable allowed-decomposition-listp)))))

;;;;;;;;;;;;;;;;;;;;

(defsection general-security-profile-necessary-condition
  :short "A condition that can be evaluated
          and that every list of code points
          in the General Security Profile satisfies."
  :long
  (xdoc::topstring
   (xdoc::p
    "A list is in the profile
     when some canonically equivalent list
     has only allowed code points
     (see @(tsee general-security-profile-p)).
     The two lists have the same form in
     Normalization Form D (NFD), which is canonical decomposition.
     The code points of that form are
     the code points of the canonical decompositions
     of the allowed code points,
     each of which satisfies @(tsee allowed-decomposition-p):
     we check that on every code point, for each version.
     So every code point of the NFD form of a list in the profile
     satisfies that predicate.")
   (xdoc::p
    "The condition looks at the code points of the NFD form
     one by one, and it is not meant to be enough.
     It is how a list is shown not to be in the profile.
     For example, U+0394 GREEK CAPITAL LETTER DELTA
     followed by U+1D42D MATHEMATICAL BOLD SMALL T
     is not in the profile, in any supported version
     (see @(see visibly-mixed-script-chunk-examples)):
     the mathematical letter is its own NFD form,
     and it does not satisfy the predicate."))

  (local
   (define allowed-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (identifier-allowed-p cp ver))
         (allowed-decomposition-listp (decomposition cp nil ver) ver))
     :hooks nil))

  (local
   (std::deflist allowed-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (allowed-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel allowed-ok-listp-of-all-code-points
    (allowed-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable allowed-ok-listp-of-cons)

  (defrule allowed-decomposition-listp-of-decomposition
    (implies (identifier-allowed-p cp ver)
             (allowed-decomposition-listp (decomposition cp nil ver) ver))
    :use (:instance allowed-ok-when-member-equal-of-allowed-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))
    :enable allowed-ok)

  (defrulel allowed-decomposition-listp-of-decompose
    (implies (identifier-allowed-listp cps ver)
             (allowed-decomposition-listp (decompose cps nil ver) ver))
    :induct t
    :enable (decompose
             identifier-allowed-listp))

  (defrulel allowed-decomposition-listp-of-canonical-order-insert
    (equal (allowed-decomposition-listp
            (canonical-order-insert cp cps ver1) ver)
           (and (allowed-decomposition-p cp ver)
                (allowed-decomposition-listp cps ver)))
    :induct t
    :enable (canonical-order-insert
             allowed-decomposition-listp))

  (defrule allowed-decomposition-listp-of-canonical-order
    (equal (allowed-decomposition-listp (canonical-order cps ver1) ver)
           (allowed-decomposition-listp cps ver))
    :induct t
    :enable (canonical-order
             allowed-decomposition-listp))

  (defrulel allowed-decomposition-listp-of-nfd-when-identifier-allowed-listp
    (implies (identifier-allowed-listp cps ver)
             (allowed-decomposition-listp (nfd cps ver) ver))
    :enable nfd)

  (defruled allowed-decomposition-listp-of-nfd-when-general-security-profile-p
    (implies (general-security-profile-p cps ver)
             (allowed-decomposition-listp (nfd cps ver) ver))
    :enable (general-security-profile-p
             canonical-equivalent-p)
    :disable allowed-decomposition-listp-of-nfd-when-identifier-allowed-listp
    :use (:instance
          allowed-decomposition-listp-of-nfd-when-identifier-allowed-listp
          (cps (general-security-profile-p-witness cps ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define script-with-writing-system-p ((script script-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a script comes with
          a writing system that uses several scripts,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the scripts for which
     an augmented script set gets a writing system
     [UTS #39, Section 5.1]
     (see @(tsee augment-script-extensions)):
     Han, Bopomofo, Hiragana, Katakana and Hangul,
     and from Unicode 18.0.0 on, Latin."))
  (b* ((script (script-fix script)))
    (or (equal script (script-han))
        (equal script (script-bopomofo))
        (equal script (script-hiragana))
        (equal script (script-katakana))
        (equal script (script-hangul))
        (and (equal script (script-latin))
             (version<= (version-v18.0.0) ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defsection scripts-with-writing-systems
  :short "A string whose resolved script set has a script
          that comes with a writing system
          satisfies the conditions for no chunk."
  :long
  (xdoc::topstring
   (xdoc::p
    "The augmented script set of a character
     that has such a script also has the writing system,
     and ALL has every element.
     So a resolved script set that has the script
     has the writing system,
     which is not a script,
     and condition (c) of [UTS #55, Section 5.1.2.2] does not hold
     (see @(see chunk-witnesses-have-scripts-only)).
     The case of Latin from Unicode 18.0.0 on
     is the theorem of that topic;
     the others hold in every supported version:
     no string that satisfies the conditions for a chunk
     can be written in Han characters, in Bopomofo,
     in Hiragana, in Katakana or in Hangul alone."))

  (local
   (define script-writing-system ((script script-p) (ver versionp))
     :returns (system writing-system-p)
     (b* ((script (script-fix script)))
       (cond ((equal script (script-hiragana)) (writing-system-japanese))
             ((equal script (script-katakana)) (writing-system-japanese))
             ((equal script (script-hangul)) (writing-system-korean))
             ((and (equal script (script-latin))
                   (version<= (version-v18.0.0) ver))
              (writing-system-traditional-han-with-latin))
             (t (writing-system-han-with-bopomofo))))
     ///
     (defrule writing-system-kind-of-script-writing-system
       (not (equal (writing-system-kind (script-writing-system script ver))
                   :script)))))

  (defrulel script-writing-system-in-resolved-script-set
    (implies (and (script-p script)
                  (script-with-writing-system-p script ver)
                  (script-set-in (writing-system-script script)
                                 (resolved-script-set cps ver)))
             (script-set-in (script-writing-system script ver)
                            (resolved-script-set cps ver)))
    :induct (len cps)
    :enable (resolved-script-set
             code-point-augmented-script-set
             augment-script-extensions
             script-set-in
             script-with-writing-system-p
             script-writing-system
             len))

  (defrule not-chunk-script-witness-p-when-script-with-writing-system
    (implies (and (script-with-writing-system-p script ver)
                  (script-set-in (writing-system-script script)
                                 (resolved-script-set y ver)))
             (not (chunk-script-witness-p y x direction ver)))
    :rule-classes nil
    :use ((:instance script-writing-system-in-resolved-script-set
                     (script (script-fix script))
                     (cps y))
          (:instance
           not-chunk-script-witness-p-when-writing-system-in-resolved-script-set
           (system (script-writing-system (script-fix script) ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define chunk-witness-code-point-p ((cp code-point-p)
                                    (system writing-system-p)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :short "Check a condition that every code point of a string satisfies
          when the string satisfies the conditions for a chunk
          and its resolved script set has a given element,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Such a string is in the General Security Profile,
     and the element is in the augmented script set
     of each of its code points
     (see @(see visibly-mixed-script-chunks)).
     So this checks that the element is
     in the augmented script set of the code point,
     and that the code points of its canonical decomposition
     satisfy @(tsee allowed-decomposition-p)."))
  (and (script-set-in system (code-point-augmented-script-set cp ver))
       (allowed-decomposition-listp (decomposition cp nil ver) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist chunk-witness-code-point-listp (x system ver)
  :guard (and (code-point-listp x)
              (writing-system-p system)
              (versionp ver))
  :short "Check if every code point of a list
          satisfies @(tsee chunk-witness-code-point-p),
          in a version of Unicode."
  (chunk-witness-code-point-p x system ver)

  ///

  (fty::deffixequiv chunk-witness-code-point-listp
    :args ((x code-point-listp) (system writing-system-p) (ver versionp))
    :hints (("Goal"
             :induct (chunk-witness-code-point-listp x system ver)
             :in-theory (enable chunk-witness-code-point-listp))))

  (defrulel chunk-witness-code-point-listp-when-decompose
    (implies (and (script-set-in system (resolved-script-set cps ver))
                  (allowed-decomposition-listp (decompose cps nil ver) ver))
             (chunk-witness-code-point-listp cps system ver))
    :induct (len cps)
    :enable (resolved-script-set
             decompose
             chunk-witness-code-point-listp
             chunk-witness-code-point-p
             len))

  (defruled chunk-witness-code-point-listp-when-general-security-profile-p
    (implies (and (script-set-in system (resolved-script-set cps ver))
                  (general-security-profile-p cps ver))
             (chunk-witness-code-point-listp cps system ver))
    :enable nfd
    :use allowed-decomposition-listp-of-nfd-when-general-security-profile-p))

;;;;;;;;;;;;;;;;;;;;

(define skeleton-source-p ((cp code-point-p)
                           (target code-point-p)
                           (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point of a string can give
          a code point of the bidirectional skeleton of the string,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bidirectional skeleton of a string
     is the internal skeleton of the string as it is displayed
     (see @(tsee bidi-skeleton)).
     The string as displayed has the code points of the string,
     some of them replaced by their mirroring glyphs
     (see @(tsee bidi-display)).
     So a code point of the skeleton is
     in the internal skeleton of a code point of the string
     or of its mirroring glyph:
     that is what this checks,
     for a code point of the string and one of the skeleton."))
  (b* ((target (code-point-fix target))
       (glyph? (code-point-bidi-mirroring-glyph cp ver)))
    (or (and (member-equal target (internal-skeleton (list cp) ver))
             t)
        (and glyph?
             (member-equal target
                           (internal-skeleton (list (code-point-fix glyph?))
                                              ver))
             t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define skeleton-unreached-p ((cp code-point-p)
                              (target code-point-p)
                              (system writing-system-p)
                              (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that a code point does not both
          satisfy @(tsee chunk-witness-code-point-p)
          and give a code point of a skeleton,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee skeleton-source-p) for the second condition."))
  (not (and (chunk-witness-code-point-p cp system ver)
            (skeleton-source-p cp target ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist skeleton-unreached-listp (x target system ver)
  :guard (and (code-point-listp x)
              (code-point-p target)
              (writing-system-p system)
              (versionp ver))
  :short "Check that every code point of a list
          satisfies @(tsee skeleton-unreached-p),
          in a version of Unicode."
  (skeleton-unreached-p x target system ver)

  ///

  (fty::deffixequiv skeleton-unreached-listp
    :args ((x code-point-listp)
           (target code-point-p)
           (system writing-system-p)
           (ver versionp))
    :hints (("Goal"
             :induct (skeleton-unreached-listp x target system ver)
             :in-theory (enable skeleton-unreached-listp)))))

;;;;;;;;;;;;;;;;;;;;

(define skeleton-code-point-out-of-reach-p ((target code-point-p)
                                            (system writing-system-p)
                                            (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that every code point
          satisfies @(tsee skeleton-unreached-p),
          for a code point of a skeleton
          and an element of a resolved script set,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This goes through all the code points
     (see @(tsee all-code-points)).
     When it holds,
     no string that satisfies the conditions for a chunk,
     and whose resolved script set has the element,
     has the code point in its bidirectional skeleton
     (see @(see visibly-mixed-script-chunks))."))
  (skeleton-unreached-listp (all-code-points) target system ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define skeleton-out-of-reach-p ((skeleton code-point-listp)
                                 (system writing-system-p)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check that some code point of a skeleton
          satisfies @(tsee skeleton-code-point-out-of-reach-p),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Then no string that satisfies the conditions for a chunk,
     and whose resolved script set has the given element,
     has that skeleton."))
  (and (consp skeleton)
       (or (skeleton-code-point-out-of-reach-p (car skeleton) system ver)
           (skeleton-out-of-reach-p (cdr skeleton) system ver)))
  :hooks nil

  ///

  (fty::deffixequiv skeleton-out-of-reach-p
    :hints (("Goal"
             :induct (skeleton-out-of-reach-p skeleton system ver)
             :expand ((skeleton-out-of-reach-p skeleton system ver)
                      (skeleton-out-of-reach-p
                       (code-point-list-fix skeleton) system ver)
                      (skeleton-out-of-reach-p
                       skeleton (writing-system-fix system) ver)
                      (skeleton-out-of-reach-p
                       skeleton system (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;

(define chunk-script-blocked-p ((script script-p)
                                (skeleton code-point-listp)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check a condition that is enough for no string
          that satisfies the conditions for a chunk
          to have a given script in its resolved script set
          and a given skeleton,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The script comes with a writing system that uses several scripts
     (see @(tsee script-with-writing-system-p)),
     or some code point of the skeleton is out of reach
     (see @(tsee skeleton-out-of-reach-p))."))
  (or (script-with-writing-system-p script ver)
      (skeleton-out-of-reach-p skeleton (writing-system-script script) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist chunk-script-blocked-listp (x skeleton ver)
  :guard (and (script-listp x)
              (code-point-listp skeleton)
              (versionp ver))
  :short "Check that every script of a list
          satisfies @(tsee chunk-script-blocked-p),
          in a version of Unicode."
  (chunk-script-blocked-p x skeleton ver)

  ///

  (fty::deffixequiv chunk-script-blocked-listp
    :args ((x script-listp) (skeleton code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (chunk-script-blocked-listp x skeleton ver)
             :in-theory (enable chunk-script-blocked-listp)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel script-listp-of-remove-duplicates-equal
  (implies (script-listp x)
           (script-listp (remove-duplicates-equal x)))
  :induct (len x)
  :enable (remove-duplicates-equal len))

(define chunk-scripts-blocked-p ((x code-point-listp)
                                 (direction paragraph-direction-p)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check a condition that is enough for no string
          to satisfy the conditions for an identifier chunk,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every script of the @('Script_Extensions')
     of the characters of the chunk
     (see @(tsee code-point-list-script-extensions))
     is blocked for the bidirectional skeleton of the chunk
     (see @(tsee chunk-script-blocked-p)).
     See @(see visibly-mixed-script-chunks) for why this is enough,
     and @(see visibly-mixed-script-chunk-theorems) for the theorems.
     This predicate is executable."))
  (chunk-script-blocked-listp
   (remove-duplicates-equal (code-point-list-script-extensions x ver))
   (bidi-skeleton x direction ver)
   ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

;; A code point of the bidirectional skeleton of a list
;; has a source in the list.

(local
 (define source-free-p ((cp code-point-p)
                        (target code-point-p)
                        (ver versionp))
   :returns (yes/no booleanp)
   (not (skeleton-source-p cp target ver))
   :hooks nil))

(local
 (std::deflist source-free-listp (x target ver)
   :guard (and (code-point-listp x)
               (code-point-p target)
               (versionp ver))
   (source-free-p x target ver)))

(local
 (define skeleton-lacks-p ((cp code-point-p)
                           (target code-point-p)
                           (ver versionp))
   :returns (yes/no booleanp)
   (not (member-equal (code-point-fix target)
                      (internal-skeleton (list cp) ver)))
   :hooks nil))

(local
 (std::deflist skeleton-lacks-listp (x target ver)
   :guard (and (code-point-listp x)
               (code-point-p target)
               (versionp ver))
   (skeleton-lacks-p x target ver)))

(defrulel not-member-equal-of-internal-skeleton-when-skeleton-lacks-listp
  (implies (skeleton-lacks-listp cps target ver)
           (not (member-equal (code-point-fix target)
                              (skeleton-pieces (decompose cps nil ver)
                                               ver))))
  :induct (len cps)
  :enable (decompose
           skeleton-lacks-listp
           skeleton-lacks-p
           member-equal-of-internal-skeleton-in-terms-of-skeleton-pieces
           len))

(defrulel skeleton-lacks-listp-of-bidi-mirror-chars
  (implies (source-free-listp (bidi-shown-char-list-code-points shown)
                              target
                              ver)
           (skeleton-lacks-listp (bidi-mirror-chars shown ver) target ver))
  :induct (len shown)
  :enable (bidi-mirror-chars
           bidi-mirror-char
           bidi-shown-char-list-code-points
           source-free-p
           skeleton-source-p
           skeleton-lacks-p
           len))

(defrulel source-free-listp-of-code-points-of-bidi-arrange
  (implies (source-free-listp (code-point-list-fix cps) target ver)
           (source-free-listp (bidi-shown-char-list-code-points
                               (bidi-arrange cps direction ver))
                              target
                              ver))
  :use (:instance source-free-listp-when-subsetp-equal
                  (acl2::x (bidi-shown-char-list-code-points
                            (bidi-arrange cps direction ver)))
                  (acl2::y (code-point-list-fix cps))))

(defrulel not-member-equal-of-bidi-skeleton-when-source-free-listp
  (implies (source-free-listp (code-point-list-fix cps) target ver)
           (not (member-equal (code-point-fix target)
                              (bidi-skeleton cps direction ver))))
  :enable (bidi-skeleton
           bidi-display
           member-equal-of-internal-skeleton-in-terms-of-skeleton-pieces))

;; A code point of a skeleton that is out of reach
;; is not in the bidirectional skeleton of a list of witness code points.

(defrulel skeleton-unreached-p-when-out-of-reach
  (implies (skeleton-code-point-out-of-reach-p target system ver)
           (skeleton-unreached-p cp target system ver))
  :enable skeleton-code-point-out-of-reach-p
  :use (:instance
        skeleton-unreached-p-when-member-equal-of-skeleton-unreached-listp
        (acl2::a (code-point-fix cp))
        (x (all-code-points))))

(defrulel source-free-p-when-out-of-reach
  (implies (and (skeleton-code-point-out-of-reach-p target system ver)
                (chunk-witness-code-point-p cp system ver))
           (source-free-p cp target ver))
  :enable (source-free-p
           skeleton-unreached-p)
  :disable skeleton-unreached-p-when-out-of-reach
  :use skeleton-unreached-p-when-out-of-reach)

(defrulel source-free-listp-when-out-of-reach
  (implies (and (skeleton-code-point-out-of-reach-p target system ver)
                (chunk-witness-code-point-listp cps system ver))
           (source-free-listp cps target ver))
  :induct (len cps)
  :enable (chunk-witness-code-point-listp
           source-free-listp
           len))

(defrulel not-member-equal-of-bidi-skeleton-when-out-of-reach
  (implies (and (skeleton-code-point-out-of-reach-p target system ver)
                (chunk-witness-code-point-listp cps system ver)
                (code-point-listp cps))
           (not (member-equal target (bidi-skeleton cps direction ver))))
  :disable not-member-equal-of-bidi-skeleton-when-source-free-listp
  :use (not-member-equal-of-bidi-skeleton-when-source-free-listp
        (:instance code-point-p-when-member-equal-of-code-point-listp
                   (acl2::a target)
                   (acl2::x (bidi-skeleton cps direction ver)))))

(defrulel not-subsetp-equal-of-bidi-skeleton-when-out-of-reach
  (implies (and (skeleton-out-of-reach-p skeleton system ver)
                (code-point-listp skeleton)
                (chunk-witness-code-point-listp cps system ver)
                (code-point-listp cps))
           (not (subsetp-equal skeleton
                               (bidi-skeleton cps direction ver))))
  :induct (len skeleton)
  :enable (skeleton-out-of-reach-p
           subsetp-equal
           len))

;; The element of the resolved script set that the proof takes.

(defrulel script-set-of->members-under-iff-when-not-empty
  (implies (and (not (script-set-empty-p set))
                (not (equal (script-set-kind set) :all)))
           (iff (script-set-of->members set)
                t))
  :enable script-set-empty-p)

(defrulel writing-system-p-of-car-of-members
  (implies (and (not (script-set-empty-p set))
                (not (equal (script-set-kind set) :all)))
           (writing-system-p (car (script-set-of->members set))))
  :enable script-set-empty-p)

(defrulel script-set-in-of-car-of-members
  (implies (and (not (script-set-empty-p set))
                (not (equal (script-set-kind set) :all)))
           (script-set-in (car (script-set-of->members set)) set))
  :enable (script-set-in
           script-set-empty-p))

(defrulel member-equal-of-car-of-members-when-within-scripts
  (implies (and (not (script-set-empty-p set))
                (not (equal (script-set-kind set) :all))
                (script-set-within-scripts-p set scripts))
           (member-equal (car (script-set-of->members set))
                         (scripts-to-writing-systems scripts)))
  :enable (script-set-within-scripts-p
           script-set-empty-p)
  :use (:instance acl2::subsetp-member
                  (acl2::a (car (script-set-of->members set)))
                  (acl2::x (script-set-of->members set))
                  (acl2::y (scripts-to-writing-systems scripts))))

(defrulel chunk-script-blocked-p-when-member-of-scripts-to-writing-systems
  (implies (and (chunk-script-blocked-listp (remove-duplicates-equal scripts)
                                            skeleton
                                            ver)
                (script-listp scripts)
                (writing-system-p system)
                (member-equal system (scripts-to-writing-systems scripts)))
           (and (equal (writing-system-kind system) :script)
                (chunk-script-blocked-p (writing-system-script->script system)
                                        skeleton
                                        ver)))
  :disable (member-equal-of-scripts-to-writing-systems-when-not-script
            member-equal-of-scripts-to-writing-systems-when-script)
  :use (member-equal-of-scripts-to-writing-systems-when-not-script
        member-equal-of-scripts-to-writing-systems-when-script
        (:instance
         chunk-script-blocked-p-when-member-equal-of-chunk-script-blocked-listp
         (acl2::a (writing-system-script->script system))
         (x (remove-duplicates-equal scripts)))))

(defrulel blocked-script-in-script-set
  (implies (and (not (script-set-empty-p set))
                (not (equal (script-set-kind set) :all))
                (script-set-within-scripts-p set scripts)
                (script-listp scripts)
                (chunk-script-blocked-listp (remove-duplicates-equal scripts)
                                            skeleton
                                            ver))
           (b* ((system (car (script-set-of->members set))))
             (and (writing-system-p system)
                  (equal (writing-system-kind system) :script)
                  (script-set-in system set)
                  (chunk-script-blocked-p
                   (writing-system-script->script system)
                   skeleton
                   ver))))
  :rule-classes nil
  :use (:instance
        chunk-script-blocked-p-when-member-of-scripts-to-writing-systems
        (system (car (script-set-of->members set)))))

;; No witness whose resolved script set has a blocked script.

(defrulel not-chunk-witness-p-when-script-blocked
  (implies (and (code-point-listp y)
                (writing-system-p system)
                (equal (writing-system-kind system) :script)
                (script-set-in system (resolved-script-set y ver))
                (chunk-script-blocked-p (writing-system-script->script system)
                                        (bidi-skeleton x direction ver)
                                        ver))
           (not (chunk-witness-p y x direction ver)))
  :rule-classes nil
  :enable (chunk-witness-p
           chunk-script-witness-p
           bidi-confusable-p
           chunk-script-blocked-p
           chunk-witness-code-point-listp-when-general-security-profile-p)
  :use ((:instance not-chunk-script-witness-p-when-script-with-writing-system
                   (script (writing-system-script->script system)))
        (:instance not-subsetp-equal-of-bidi-skeleton-when-out-of-reach
                   (skeleton (bidi-skeleton x direction ver))
                   (cps y))))

;;;;;;;;;;;;;;;;;;;;

(defsection visibly-mixed-script-chunk-theorems
  :short "A chunk whose scripts are all blocked has no witness;
          if its restriction level is greater than Highly Restrictive,
          it is visibly mixed-script."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see visibly-mixed-script-chunks) for the argument,
     and @(tsee chunk-scripts-blocked-p) for the check.
     The first theorem says that no string
     satisfies the conditions (a) to (d) for the chunk;
     the others put that in terms of
     @(tsee chunk-has-witness-p),
     @(tsee visibly-mixed-script-chunk-p)
     and @(tsee confusing-chunk-p)."))

  (defrulel not-chunk-witness-p-when-chunk-scripts-blocked-p-lemma
    (implies (and (chunk-scripts-blocked-p x direction ver)
                  (code-point-listp y))
             (not (chunk-witness-p y x direction ver)))
    :enable (chunk-scripts-blocked-p
             chunk-witness-p
             chunk-script-witness-p)
    :use ((:instance blocked-script-in-script-set
                     (set (resolved-script-set y ver))
                     (scripts (code-point-list-script-extensions x ver))
                     (skeleton (bidi-skeleton x direction ver)))
          (:instance not-chunk-witness-p-when-script-blocked
                     (system (car (script-set-of->members
                                   (resolved-script-set y ver)))))))

  (defruled not-chunk-witness-p-when-chunk-scripts-blocked-p
    (implies (chunk-scripts-blocked-p x direction ver)
             (not (chunk-witness-p y x direction ver)))
    :use (:instance not-chunk-witness-p-when-chunk-scripts-blocked-p-lemma
                    (y (code-point-list-fix y))))

  (defruled not-chunk-has-witness-p-when-chunk-scripts-blocked-p
    (implies (chunk-scripts-blocked-p x direction ver)
             (not (chunk-has-witness-p x direction ver)))
    :enable (chunk-has-witness-p
             not-chunk-witness-p-when-chunk-scripts-blocked-p))

  (defruled visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p
    (implies (and (chunk-above-highly-restrictive-p x profile ver)
                  (chunk-scripts-blocked-p x direction ver))
             (visibly-mixed-script-chunk-p x profile direction ver))
    :enable (visibly-mixed-script-chunk-p
             not-chunk-has-witness-p-when-chunk-scripts-blocked-p))

  (defruled not-confusing-chunk-p-when-chunk-scripts-blocked-p
    (implies (chunk-scripts-blocked-p x direction ver)
             (not (confusing-chunk-p x profile direction ver)))
    :enable (confusing-chunk-p
             not-chunk-has-witness-p-when-chunk-scripts-blocked-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection visibly-mixed-script-chunk-examples
  :short "The identifier chunks that the specification gives
          as visibly mixed-script,
          and one that it gives as confusing."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table of [UTS #55, Section 5.1.2.2] has six chunks,
     three confusing and three visibly mixed-script
     (see @(see confusing-chunk-examples) for the first three).
     Here the direction is from left to right,
     and the profile is the General Security Profile.")
   (xdoc::ul
    (xdoc::li
     "U+0394 GREEK CAPITAL LETTER DELTA followed by the letter t:
      visibly mixed-script in every supported version.
      The letter t is out of reach of Greek,
      and U+0394 is out of reach of Latin
      (see @(tsee skeleton-code-point-out-of-reach-p)).
      The condition (d) is what excludes
      U+0394 followed by U+1D42D MATHEMATICAL BOLD SMALL T:
      that string satisfies the conditions (a) to (c) for the chunk,
      because the mathematical letter is @('Common')
      and its prototype is the letter t,
      and it is not in the General Security Profile.")
    (xdoc::li
     "U+03BC GREEK SMALL LETTER MU, U+044D CYRILLIC SMALL LETTER E
      and the letters o and w:
      visibly mixed-script in every supported version.")
    (xdoc::li
     "@('HTTP') followed by the Devanagari letters and sign
      U+0938, U+0930, U+094D, U+0935 and U+0930:
      visibly mixed-script in every supported version.")
    (xdoc::li
     "@('micro') followed by U+15AF CANADIAN SYLLABICS AIVILIK B,
      which the specification gives as confusing:
      confusing in Unicode 16.0.0 and 17.0.0,
      and visibly mixed-script from Unicode 18.0.0 on.
      The scripts of the chunk are Latin and Canadian Aboriginal.
      From Unicode 18.0.0 on, Latin comes with @('Hntl')
      (see @(see scripts-with-writing-systems)),
      and the letter r, which is the first code point
      of the skeleton of the chunk,
      is out of reach of Canadian Aboriginal.")))

  (defrulel visibly-mixed-script-chunk-example-facts-at-version-fix
    (b* ((ver (version-fix ver))
         (ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (delta-t '(#x0394 #x0074))
         (delta-math-t '(#x0394 #x1D42D))
         (mu-e-o-w '(#x03BC #x044D #x006F #x0077))
         (http-deva '(#x0048 #x0054 #x0054 #x0050
                      #x0938 #x0930 #x094D #x0935 #x0930))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (from-v18 (version<= (version-v18.0.0) ver)))
      (and (chunk-above-highly-restrictive-p delta-t gsp ver)
           (chunk-scripts-blocked-p delta-t ltr ver)
           (chunk-script-witness-p delta-math-t delta-t ltr ver)
           (not (allowed-decomposition-listp (nfd delta-math-t ver) ver))
           (chunk-above-highly-restrictive-p mu-e-o-w gsp ver)
           (chunk-scripts-blocked-p mu-e-o-w ltr ver)
           (chunk-above-highly-restrictive-p http-deva gsp ver)
           (chunk-scripts-blocked-p http-deva ltr ver)
           (chunk-above-highly-restrictive-p micro-b gsp ver)
           (equal (chunk-scripts-blocked-p micro-b ltr ver)
                  from-v18)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel visibly-mixed-script-chunk-example-facts
    (b* ((ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (delta-t '(#x0394 #x0074))
         (delta-math-t '(#x0394 #x1D42D))
         (mu-e-o-w '(#x03BC #x044D #x006F #x0077))
         (http-deva '(#x0048 #x0054 #x0054 #x0050
                      #x0938 #x0930 #x094D #x0935 #x0930))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (from-v18 (version<= (version-v18.0.0) ver)))
      (and (chunk-above-highly-restrictive-p delta-t gsp ver)
           (chunk-scripts-blocked-p delta-t ltr ver)
           (chunk-script-witness-p delta-math-t delta-t ltr ver)
           (not (allowed-decomposition-listp (nfd delta-math-t ver) ver))
           (chunk-above-highly-restrictive-p mu-e-o-w gsp ver)
           (chunk-scripts-blocked-p mu-e-o-w ltr ver)
           (chunk-above-highly-restrictive-p http-deva gsp ver)
           (chunk-scripts-blocked-p http-deva ltr ver)
           (chunk-above-highly-restrictive-p micro-b gsp ver)
           (equal (chunk-scripts-blocked-p micro-b ltr ver)
                  from-v18)))
    :rule-classes nil
    :use visibly-mixed-script-chunk-example-facts-at-version-fix)

  (defrule visibly-mixed-script-chunk-examples
    (b* ((ltr (paragraph-direction-left-to-right))
         (gsp (identifier-allowed-ranges ver))
         (delta-t '(#x0394 #x0074))
         (delta-math-t '(#x0394 #x1D42D))
         (mu-e-o-w '(#x03BC #x044D #x006F #x0077))
         (http-deva '(#x0048 #x0054 #x0054 #x0050
                      #x0938 #x0930 #x094D #x0935 #x0930))
         (micro-b '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
         (from-v18 (version<= (version-v18.0.0) ver)))
      (and (visibly-mixed-script-chunk-p delta-t gsp ltr ver)
           (chunk-script-witness-p delta-math-t delta-t ltr ver)
           (not (general-security-profile-p delta-math-t ver))
           (visibly-mixed-script-chunk-p mu-e-o-w gsp ltr ver)
           (visibly-mixed-script-chunk-p http-deva gsp ltr ver)
           (equal (visibly-mixed-script-chunk-p micro-b gsp ltr ver)
                  from-v18)
           (equal (confusing-chunk-p micro-b gsp ltr ver)
                  (not from-v18))))
    :rule-classes nil
    :use (visibly-mixed-script-chunk-example-facts
          confusing-chunk-examples
          (:instance
           allowed-decomposition-listp-of-nfd-when-general-security-profile-p
           (cps '(#x0394 #x1D42D)))
          (:instance visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p
                     (x '(#x0394 #x0074))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p
                     (x '(#x03BC #x044D #x006F #x0077))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p
                     (x '(#x0048 #x0054 #x0054 #x0050
                          #x0938 #x0930 #x094D #x0935 #x0930))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance visibly-mixed-script-chunk-p-when-chunk-scripts-blocked-p
                     (x '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance not-confusing-chunk-p-when-chunk-scripts-blocked-p
                     (x '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right)))
          (:instance not-visibly-mixed-script-chunk-p-when-confusing-chunk-p
                     (x '(#x006D #x0069 #x0063 #x0072 #x006F #x15AF))
                     (profile (identifier-allowed-ranges ver))
                     (direction (paragraph-direction-left-to-right))))))
