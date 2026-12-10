; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


(in-package "UNICODE")

(include-book "name-aliases")

(include-book "data/v16.0.0/named-sequences")
(include-book "data/v17.0.0/named-sequences")
(include-book "data/v18.0.0/named-sequences")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ named-sequences
  :parents (unicode)
  :short "The named sequences of characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Standard gives names to some sequences of characters
     that users see as one unit and that have no code point of their own
     [Unicode, Section 4.8].
     The file @('NamedSequences.txt')
     of the Unicode Character Database lists them.
     For example, @('KEYCAP NUMBER SIGN') is the name of the sequence
     of U+0023 NUMBER SIGN, U+FE0F VARIATION SELECTOR-16
     and U+20E3 COMBINING ENCLOSING KEYCAP;
     and @('LATIN SMALL LETTER I WITH MACRON AND GRAVE')
     is the name of the sequence of
     U+012B LATIN SMALL LETTER I WITH MACRON
     and U+0300 COMBINING GRAVE ACCENT.
     There are 461 named sequences in each of the supported versions,
     of two to four code points.")
   (xdoc::p
    "The name of a sequence is written like the name of a character,
     and the names of the characters, their aliases
     and the names of the sequences are in one namespace:
     no name of a sequence is the name or an alias of a character
     or the name of another sequence,
     even when the strings are compared
     by the loose matching of names
     [UAX #44, Section 5.9.2, rule UAX44-LM2],
     for which see @(tsee name-loose-key).
     This is [Stability, Name Uniqueness],
     and here it is a theorem about each supported version,
     with the theorems of @(see names-theorems)
     and of @(see name-aliases-theorems).")
   (xdoc::p
    "@(tsee named-sequence-code-points) gives
     the sequence that has a given name,
     and @(tsee loose-named-sequence-code-points) does the same
     with loose matching.
     @(tsee named-sequence-name) gives the name of a sequence.
     The theorems are in @(see named-sequences-theorems).")
   (xdoc::p
    "The file @('NamedSequencesProv.txt') lists
     the sequences whose names are provisional,
     which may change.
     This library does not have them."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define named-sequence-table ((ver versionp))
  :returns (sequences named-sequence-listp)
  :short "The named sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are in the order of the file @('NamedSequences.txt')."))
  (version-case ver
                :v16.0.0 *named-sequences-v16.0.0*
                :v17.0.0 *named-sequences-v17.0.0*
                :v18.0.0 *named-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define find-named-sequence ((name stringp)
                             (sequences named-sequence-listp))
  :returns (sequence? named-sequence-option-p)
  :short "The first named sequence of a list that has a given name."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') if no sequence of the list has that name."))
  (b* (((when (endp sequences)) nil)
       (sequence (named-sequence-fix (car sequences)))
       ((when (equal (named-sequence->name sequence) (acl2::str-fix name)))
        sequence))
    (find-named-sequence name (cdr sequences)))
  :hooks (:fix)

  ///

  (defrule named-sequence->name-of-find-named-sequence
    (implies (find-named-sequence name sequences)
             (equal (named-sequence->name
                     (find-named-sequence name sequences))
                    (acl2::str-fix name)))
    :induct t)

  (defrule member-equal-of-find-named-sequence
    (implies (and (find-named-sequence name sequences)
                  (named-sequence-listp sequences))
             (member-equal (find-named-sequence name sequences) sequences))
    :induct t)

  (defrule find-named-sequence-when-member-equal
    (implies (member-equal sequence sequences)
             (find-named-sequence (named-sequence->name sequence) sequences))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define find-named-sequence-by-key ((key stringp)
                                    (sequences named-sequence-listp))
  :returns (sequence? named-sequence-option-p)
  :short "The first named sequence of a list whose name has a given key."
  :long
  (xdoc::topstring
   (xdoc::p
    "The key of a string is what is left of it
     when the differences that the loose matching of names ignores
     are removed (see @(tsee name-loose-key)).
     The result is @('nil')
     if the name of no sequence of the list has that key."))
  (b* (((when (endp sequences)) nil)
       (sequence (named-sequence-fix (car sequences)))
       ((when (equal (name-loose-key (named-sequence->name sequence))
                     (acl2::str-fix key)))
        sequence))
    (find-named-sequence-by-key key (cdr sequences)))
  :hooks (:fix)

  ///

  (defrule name-loose-key-of-find-named-sequence-by-key
    (implies (find-named-sequence-by-key key sequences)
             (equal (name-loose-key
                     (named-sequence->name
                      (find-named-sequence-by-key key sequences)))
                    (acl2::str-fix key)))
    :induct t)

  (defrule member-equal-of-find-named-sequence-by-key
    (implies (and (find-named-sequence-by-key key sequences)
                  (named-sequence-listp sequences))
             (member-equal (find-named-sequence-by-key key sequences)
                           sequences))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define find-named-sequence-by-code-points ((cps code-point-listp)
                                            (sequences named-sequence-listp))
  :returns (sequence? named-sequence-option-p)
  :short "The first named sequence of a list
          that has given code points."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil')
     if no sequence of the list has those code points."))
  (b* (((when (endp sequences)) nil)
       (sequence (named-sequence-fix (car sequences)))
       ((when (equal (named-sequence->code-points sequence)
                     (code-point-list-fix cps)))
        sequence))
    (find-named-sequence-by-code-points cps (cdr sequences)))
  :hooks (:fix)

  ///

  (defrule named-sequence->code-points-of-find-named-sequence-by-code-points
    (implies (find-named-sequence-by-code-points cps sequences)
             (equal (named-sequence->code-points
                     (find-named-sequence-by-code-points cps sequences))
                    (code-point-list-fix cps)))
    :induct t)

  (defrule member-equal-of-find-named-sequence-by-code-points
    (implies (and (find-named-sequence-by-code-points cps sequences)
                  (named-sequence-listp sequences))
             (member-equal (find-named-sequence-by-code-points cps sequences)
                           sequences))
    :induct t))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define named-sequence-code-points ((name stringp) (ver versionp))
  :returns (cps code-point-listp)
  :short "The sequence of code points with a given name,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') if the string is not the name of a sequence.
     A named sequence has at least two code points,
     so the result is not @('nil') if the string is such a name
     (see @(see named-sequences-theorems)).
     The string has to be the name exactly."))
  (b* ((sequence? (find-named-sequence name (named-sequence-table ver))))
    (and sequence?
         (named-sequence->code-points sequence?)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define loose-named-sequence-code-points ((name stringp) (ver versionp))
  :returns (cps code-point-listp)
  :short "The sequence of code points whose name matches a string loosely,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the loose matching of names
     [UAX #44, Section 5.9.2, rule UAX44-LM2]
     applied to the names of the sequences:
     the string matches a name if the two have the same key
     (see @(tsee name-loose-key)).
     For example, @('keycap number sign') and @('Keycap_Number_Sign')
     give the sequence of @('KEYCAP NUMBER SIGN').
     The result is @('nil') if the string matches no name of a sequence.")
   (xdoc::p
    "The names are searched one after the other,
     and the key of each is computed."))
  (b* ((sequence? (find-named-sequence-by-key (name-loose-key name)
                                              (named-sequence-table ver))))
    (and sequence?
         (named-sequence->code-points sequence?)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define named-sequence-name ((cps code-point-listp) (ver versionp))
  :returns (name stringp)
  :short "The name of a sequence of code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the empty string if the sequence has no name,
     as @(tsee code-point-name) is for a code point without a name.
     The code points have to be those of the named sequence exactly:
     a sequence that is canonically equivalent to a named one
     has no name here."))
  (b* ((sequence? (find-named-sequence-by-code-points
                   cps (named-sequence-table ver))))
    (if sequence?
        (named-sequence->name sequence?)
      ""))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection named-sequences-theorems
  :short "A name gives its sequence and a sequence gives its name,
          no name of a sequence matches loosely
          a name or an alias of a character or the name of another sequence,
          and a named sequence of a version
          is one of every later version."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems about a named sequence are stated
     for a member of the list that @(tsee named-sequence-table) gives.
     They are checked on every sequence of the list, for each version.")
   (xdoc::p
    "From the name of a named sequence,
     @(tsee named-sequence-code-points)
     and @(tsee loose-named-sequence-code-points) find its code points,
     and from its code points @(tsee named-sequence-name) finds its name.
     So no two named sequences have names with the same key,
     and no two have the same code points.
     In the other direction,
     the code points that @(tsee named-sequence-code-points)
     gives for a string have that string as their name,
     and the name that @(tsee named-sequence-name)
     gives for a list of code points is the name of that list.")
   (xdoc::p
    "No name of a sequence matches loosely
     the name or an alias of a character.
     With the theorems about names and aliases
     (see @(see names-theorems) and @(see name-aliases-theorems)),
     this is the promise of the Unicode Standard
     that the names of the characters, their aliases
     and the names of the sequences are unique in one namespace
     [Stability, Name Uniqueness], for each supported version.")
   (xdoc::p
    "A named sequence has at least two code points,
     which are scalar values and are assigned;
     its name, like the name of a character, is made of
     capital letters, digits, spaces and hyphens,
     and is not empty.")
   (xdoc::p
    "The last theorem is the stability of named sequences
     [Stability, Named Character Sequence Stability]:
     a name of a sequence in a version
     is the name of the same sequence in every later version,
     in the order of @(tsee version<=).
     It is disabled by default."))

  ;; What is checked on each named sequence of a version.

  (local
   (define sequence-ok ((sequence named-sequence-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* (((named-sequence sequence))
          (key (name-loose-key sequence.name))
          (sequences (named-sequence-table ver)))
       (and (name-char-listp (coerce sequence.name 'list))
            (not (equal sequence.name ""))
            (<= 2 (len sequence.code-points))
            (scalar-value-listp sequence.code-points)
            (assigned-listp sequence.code-points ver)
            (equal (find-named-sequence-by-key key sequences)
                   (named-sequence-fix sequence))
            (equal (find-named-sequence-by-code-points sequence.code-points
                                                       sequences)
                   (named-sequence-fix sequence))
            (not (name-key-code-point key ver))
            (not (name-alias-key-code-point key ver))))
     :hooks nil))

  (local
   (std::deflist sequence-ok-listp (x ver)
     :guard (and (named-sequence-listp x)
                 (versionp ver))
     (sequence-ok x ver)))

  (defrulel sequence-ok-listp-of-named-sequence-table
    (sequence-ok-listp (named-sequence-table ver) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             named-sequence-table))

  (defrulel sequence-ok-when-member-equal-of-named-sequence-table
    (implies (member-equal sequence (named-sequence-table ver))
             (sequence-ok sequence (version-fix ver)))
    :rule-classes nil
    :use (:instance sequence-ok-when-member-equal-of-sequence-ok-listp
                    (acl2::a sequence)
                    (x (named-sequence-table ver))
                    (ver (version-fix ver))))

  ;; The lemma above is used in what follows, with SEQUENCE-OK opened;
  ;; the rule of the list predicate would rewrite its conclusion away.

  (local
   (in-theory (disable sequence-ok-when-member-equal-of-sequence-ok-listp)))

  (defrulel named-sequence-p-when-member-equal-of-named-sequence-listp
    (implies (and (member-equal sequence sequences)
                  (named-sequence-listp sequences))
             (named-sequence-p sequence))
    :induct t
    :enable member-equal)

  ;; A name gives its sequence, and a sequence gives its name.

  (defrulel find-named-sequence-by-key-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (equal (find-named-sequence-by-key
                     (name-loose-key (named-sequence->name sequence))
                     (named-sequence-table ver))
                    sequence))
    :use sequence-ok-when-member-equal-of-named-sequence-table
    :enable sequence-ok)

  (defrulel find-named-sequence-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (equal (find-named-sequence (named-sequence->name sequence)
                                         (named-sequence-table ver))
                    sequence))
    :disable (find-named-sequence-by-key-when-member
              find-named-sequence-when-member-equal)
    :use (find-named-sequence-by-key-when-member
          (:instance find-named-sequence-when-member-equal
                     (sequences (named-sequence-table ver)))
          (:instance find-named-sequence-by-key-when-member
                     (sequence (find-named-sequence
                                (named-sequence->name sequence)
                                (named-sequence-table ver))))))

  (defrule named-sequence-code-points-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (equal (named-sequence-code-points
                     (named-sequence->name sequence) ver)
                    (named-sequence->code-points sequence)))
    :enable named-sequence-code-points)

  (defrule loose-named-sequence-code-points-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (equal (loose-named-sequence-code-points
                     (named-sequence->name sequence) ver)
                    (named-sequence->code-points sequence)))
    :enable loose-named-sequence-code-points)

  (defrule named-sequence-name-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (equal (named-sequence-name
                     (named-sequence->code-points sequence) ver)
                    (named-sequence->name sequence)))
    :enable (named-sequence-name
             sequence-ok)
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  ;; What holds of a named sequence.

  (defrule len-of-named-sequence->code-points-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (<= 2 (len (named-sequence->code-points sequence))))
    :rule-classes :linear
    :enable sequence-ok
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  (defrule scalar-value-listp-of-named-sequence->code-points-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (scalar-value-listp (named-sequence->code-points sequence)))
    :enable sequence-ok
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  (defrule assigned-listp-of-named-sequence->code-points-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (assigned-listp (named-sequence->code-points sequence) ver))
    :enable sequence-ok
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  (defrule name-char-listp-of-named-sequence->name-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (name-char-listp
              (coerce (named-sequence->name sequence) 'list)))
    :enable sequence-ok
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  (defrule named-sequence->name-not-empty-when-member
    (implies (member-equal sequence (named-sequence-table ver))
             (not (equal (named-sequence->name sequence) "")))
    :enable sequence-ok
    :use sequence-ok-when-member-equal-of-named-sequence-table)

  ;; In the other direction.

  (defrule named-sequence-name-of-named-sequence-code-points
    (implies (named-sequence-code-points name ver)
             (equal (named-sequence-name
                     (named-sequence-code-points name ver) ver)
                    (acl2::str-fix name)))
    :enable named-sequence-code-points
    :disable named-sequence-name-when-member
    :use (:instance named-sequence-name-when-member
                    (sequence (find-named-sequence
                               name (named-sequence-table ver)))))

  (defrule named-sequence-code-points-of-named-sequence-name
    (implies (not (equal (named-sequence-name cps ver) ""))
             (equal (named-sequence-code-points
                     (named-sequence-name cps ver) ver)
                    (code-point-list-fix cps)))
    :enable named-sequence-name
    :disable named-sequence-code-points-when-member
    :use (:instance named-sequence-code-points-when-member
                    (sequence (find-named-sequence-by-code-points
                               cps (named-sequence-table ver)))))

  (defrule len-of-named-sequence-code-points
    (implies (named-sequence-code-points name ver)
             (<= 2 (len (named-sequence-code-points name ver))))
    :rule-classes :linear
    :enable named-sequence-code-points
    :disable
    len-of-named-sequence->code-points-when-member
    :use (:instance
          len-of-named-sequence->code-points-when-member
          (sequence (find-named-sequence name (named-sequence-table ver)))))

  ;; No two named sequences have names that match loosely.

  (defrule named-sequences-equal-when-names-match-loosely
    (implies (and (member-equal sequence1 (named-sequence-table ver))
                  (member-equal sequence2 (named-sequence-table ver))
                  (equal (name-loose-key (named-sequence->name sequence1))
                         (name-loose-key (named-sequence->name sequence2))))
             (equal sequence1 sequence2))
    :rule-classes nil
    :disable find-named-sequence-by-key-when-member
    :use ((:instance find-named-sequence-by-key-when-member
                     (sequence sequence1))
          (:instance find-named-sequence-by-key-when-member
                     (sequence sequence2))))

  ;; No name of a sequence matches a name or an alias loosely.

  (defrule not-loose-name-or-alias-code-point-when-named-sequence
    (implies (loose-named-sequence-code-points name ver)
             (not (loose-name-or-alias-code-point name ver)))
    :enable (loose-named-sequence-code-points
             loose-name-or-alias-code-point
             loose-name-code-point
             loose-name-alias-code-point
             sequence-ok)
    :use (:instance sequence-ok-when-member-equal-of-named-sequence-table
                    (sequence (find-named-sequence-by-key
                               (name-loose-key name)
                               (named-sequence-table ver)))))

  (defrule not-loose-named-sequence-code-points-of-code-point-name
    (not (loose-named-sequence-code-points (code-point-name cp ver) ver))
    :cases ((equal (code-point-name cp ver) ""))
    :disable (not-loose-name-or-alias-code-point-when-named-sequence
              loose-name-or-alias-code-point-of-code-point-name)
    :use ((:instance not-loose-name-or-alias-code-point-when-named-sequence
                     (name (code-point-name cp ver)))
          loose-name-or-alias-code-point-of-code-point-name)
    :prep-lemmas
    ((defrule lemma
       (not (loose-named-sequence-code-points "" ver))
       :use lemma-at-version-fix
       :prep-lemmas
       ((defrule lemma-at-version-fix
          (b* ((ver (version-fix ver)))
            (not (loose-named-sequence-code-points "" ver)))
          :rule-classes nil
          :enable version-fix-in-terms-of-version-case)))))

  ;; A named sequence of a version is one of every later version.

  (local
   (define stable-ok ((sequence named-sequence-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (find-named-sequence (named-sequence->name sequence)
                                 (named-sequence-table ver))
            (named-sequence-fix sequence))
     :hooks nil))

  (local
   (std::deflist stable-ok-listp (x ver)
     :guard (and (named-sequence-listp x)
                 (versionp ver))
     (stable-ok x ver)))

  (local
   (define all-stable-ok ((ver1 versionp) (ver2 versionp))
     :returns (yes/no booleanp)
     (stable-ok-listp (named-sequence-table ver1) ver2)
     :hooks nil))

  (defrulel all-stable-ok-when-version<=
    (implies (version<= (version-fix ver1) (version-fix ver2))
             (all-stable-ok (version-fix ver1) (version-fix ver2)))
    :rule-classes nil
    :enable (version-fix-in-terms-of-version-case
             version<=
             version-rank))

  (defruled named-sequence-code-points-of-later-version
    (implies (and (version<= ver1 ver2)
                  (named-sequence-code-points name ver1))
             (equal (named-sequence-code-points name ver2)
                    (named-sequence-code-points name ver1)))
    :enable (named-sequence-code-points
             stable-ok
             all-stable-ok)
    :disable stable-ok-when-member-equal-of-stable-ok-listp
    :use (all-stable-ok-when-version<=
          (:instance stable-ok-when-member-equal-of-stable-ok-listp
                     (acl2::a (find-named-sequence
                               name (named-sequence-table ver1)))
                     (x (named-sequence-table ver1))
                     (ver (version-fix ver2))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection named-sequences-examples
  :short "Examples of named sequences."
  :long
  (xdoc::topstring
   (xdoc::p
    "In every supported version:
     @('KEYCAP NUMBER SIGN') is the name of the sequence
     U+0023, U+FE0F, U+20E3,
     and that sequence is also found by loose matching;
     @('LATIN SMALL LETTER I WITH MACRON AND GRAVE')
     is the name of the sequence U+012B, U+0300;
     the sequence U+0069, U+0304, U+0300,
     which is canonically equivalent to that one, has no name;
     @('LATIN SMALL LETTER A'), the name of a character,
     is not the name of a sequence;
     and there are 461 named sequences."))

  (defrulel named-sequences-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (equal (named-sequence-code-points "KEYCAP NUMBER SIGN" ver)
                  '(#x0023 #xFE0F #x20E3))
           (equal (loose-named-sequence-code-points "keycap number-sign" ver)
                  '(#x0023 #xFE0F #x20E3))
           (equal (named-sequence-code-points "keycap number-sign" ver)
                  nil)
           (equal (named-sequence-name '(#x0023 #xFE0F #x20E3) ver)
                  "KEYCAP NUMBER SIGN")
           (equal (named-sequence-code-points
                   "LATIN SMALL LETTER I WITH MACRON AND GRAVE" ver)
                  '(#x012B #x0300))
           (equal (named-sequence-name '(#x012B #x0300) ver)
                  "LATIN SMALL LETTER I WITH MACRON AND GRAVE")
           (equal (named-sequence-name '(#x0069 #x0304 #x0300) ver)
                  "")
           (equal (named-sequence-code-points "LATIN SMALL LETTER A" ver)
                  nil)
           (equal (len (named-sequence-table ver))
                  461)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule named-sequences-examples
    (and (equal (named-sequence-code-points "KEYCAP NUMBER SIGN" ver)
                '(#x0023 #xFE0F #x20E3))
         (equal (loose-named-sequence-code-points "keycap number-sign" ver)
                '(#x0023 #xFE0F #x20E3))
         (equal (named-sequence-code-points "keycap number-sign" ver)
                nil)
         (equal (named-sequence-name '(#x0023 #xFE0F #x20E3) ver)
                "KEYCAP NUMBER SIGN")
         (equal (named-sequence-code-points
                 "LATIN SMALL LETTER I WITH MACRON AND GRAVE" ver)
                '(#x012B #x0300))
         (equal (named-sequence-name '(#x012B #x0300) ver)
                "LATIN SMALL LETTER I WITH MACRON AND GRAVE")
         (equal (named-sequence-name '(#x0069 #x0304 #x0300) ver)
                "")
         (equal (named-sequence-code-points "LATIN SMALL LETTER A" ver)
                nil)
         (equal (len (named-sequence-table ver))
                461))
    :rule-classes nil
    :use named-sequences-examples-at-version-fix))
