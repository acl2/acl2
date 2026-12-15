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
(include-book "combining-classes")
(include-book "soft-dotted")
(include-book "special-casing-tables")
(include-book "case-conversions")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ casing-contexts
  :parents (case-conversions)
  :short "The casing contexts @('After_Soft_Dotted'), @('More_Above'),
          @('Before_Dot') and @('After_I'),
          and the conditions of a line of @('SpecialCasing.txt')."
  :long
  (xdoc::topstring
   (xdoc::p
    "A casing context is a condition on the characters
     before or after a character C in a string
     [Unicode, Section 3.13.1, D138 and Table 3-17].
     The table has five.
     @('Final_Sigma') is in @(see case-conversions)
     (see @(tsee final-sigma-p)).
     Here are the other four,
     which only the lines of @('SpecialCasing.txt') for a language use
     (see @(see tailored-case-conversions)).")
   (xdoc::p
    "Each of the four looks for one character
     before C or after C,
     and lets characters be in between
     if their @('Canonical_Combining_Class') is neither 0 nor 230.
     Those are the combining marks that are not above the base character:
     the class 230 is that of the marks above,
     and the class 0 is that of the base characters
     and of some marks.
     So the context is about the base character
     and the marks above it,
     whatever marks below or attached are written between them.")
   (xdoc::p
    "The table gives each context as a description
     and as a regular expression,
     which it calls equivalent.
     The functions here follow the descriptions;
     the regular expressions are not modeled.
     In them, a @('*') consumes as many characters as it can,
     so the two could differ if a character that a context looks for
     were one that it goes past.
     The theorems in @(see casing-context-theorems) say that none is:
     the characters that are looked for have the class 0 or 230.")
   (xdoc::p
    "The context is in the string that is converted,
     not in the result of the conversion,
     as the file @('SpecialCasing.txt') says.
     As for @('Final_Sigma'),
     the functions take the characters before C, the nearest first,
     and the characters after C."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define after-soft-dotted-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in the casing context
          @('After_Soft_Dotted'), in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first.
     The context holds when a character
     that has the @('Soft_Dotted') property is before the character,
     with no character of combining class 0 or 230 in between
     [Unicode, Section 3.13.1, Table 3-17].
     So we go back:
     a character with the property ends the search with yes,
     and another character whose class is 0 or 230 ends it with no.")
   (xdoc::p
    "The regular expression of the table is
     @('[\\p{Soft_Dotted}] ([^\\p{ccc=230} \\p{ccc=0}])*')
     before the character."))
  (b* (((when (endp before)) nil)
       (cp (car before))
       ((when (soft-dotted-p cp ver)) t)
       (ccc (canonical-combining-class cp ver))
       ((when (or (equal ccc 0)
                  (equal ccc 230)))
        nil))
    (after-soft-dotted-p (cdr before) ver))
  :hooks nil

  ///

  (fty::deffixequiv after-soft-dotted-p
    :hints (("Goal"
             :induct (after-soft-dotted-p before ver)
             :expand ((after-soft-dotted-p before ver)
                      (after-soft-dotted-p (code-point-list-fix before)
                                           ver))))))

;;;;;;;;;;;;;;;;;;;;

(define more-above-p ((after code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in the casing context @('More_Above'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('after') has the characters after the character.
     The context holds when the character is followed
     by a character of combining class 230,
     with no character of combining class 0 or 230 in between
     [Unicode, Section 3.13.1, Table 3-17].
     So we go forward:
     a character whose class is 230 ends the search with yes,
     and one whose class is 0 ends it with no.")
   (xdoc::p
    "The regular expression of the table is
     @('[^\\p{ccc=230}\\p{ccc=0}]* [\\p{ccc=230}]')
     after the character."))
  (b* (((when (endp after)) nil)
       (ccc (canonical-combining-class (car after) ver))
       ((when (equal ccc 230)) t)
       ((when (equal ccc 0)) nil))
    (more-above-p (cdr after) ver))
  :hooks nil

  ///

  (fty::deffixequiv more-above-p
    :hints (("Goal"
             :induct (more-above-p after ver)
             :expand ((more-above-p after ver)
                      (more-above-p (code-point-list-fix after) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define before-dot-p ((after code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in the casing context @('Before_Dot'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('after') has the characters after the character.
     The context holds when the character is followed
     by U+0307 COMBINING DOT ABOVE;
     characters whose combining class is neither 0 nor 230
     may be in between
     [Unicode, Section 3.13.1, Table 3-17].
     So we go forward:
     U+0307 ends the search with yes,
     and another character whose class is 0 or 230 ends it with no.")
   (xdoc::p
    "The regular expression of the table is
     @('([^\\p{ccc=230} \\p{ccc=0}])* [\\u0307]')
     after the character."))
  (b* (((when (endp after)) nil)
       (cp (code-point-fix (car after)))
       ((when (equal cp #x0307)) t)
       (ccc (canonical-combining-class cp ver))
       ((when (or (equal ccc 0)
                  (equal ccc 230)))
        nil))
    (before-dot-p (cdr after) ver))
  :hooks nil

  ///

  (fty::deffixequiv before-dot-p
    :hints (("Goal"
             :induct (before-dot-p after ver)
             :expand ((before-dot-p after ver)
                      (before-dot-p (code-point-list-fix after) ver))))))

;;;;;;;;;;;;;;;;;;;;

(define after-i-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in the casing context @('After_I'),
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first.
     The context holds when U+0049 LATIN CAPITAL LETTER I
     is before the character,
     with no character of combining class 230 or 0 in between
     [Unicode, Section 3.13.1, Table 3-17].
     So we go back:
     U+0049 ends the search with yes,
     and another character whose class is 0 or 230 ends it with no.")
   (xdoc::p
    "The regular expression of the table is
     @('[I] ([^\\p{ccc=230} \\p{ccc=0}])*')
     before the character."))
  (b* (((when (endp before)) nil)
       (cp (code-point-fix (car before)))
       ((when (equal cp #x0049)) t)
       (ccc (canonical-combining-class cp ver))
       ((when (or (equal ccc 0)
                  (equal ccc 230)))
        nil))
    (after-i-p (cdr before) ver))
  :hooks nil

  ///

  (fty::deffixequiv after-i-p
    :hints (("Goal"
             :induct (after-i-p before ver)
             :expand ((after-i-p before ver)
                      (after-i-p (code-point-list-fix before) ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define casing-context-holds-p ((context casing-context-p)
                                (before code-point-listp)
                                (after code-point-listp)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a character is in a casing context,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list @('before') has the characters before the character,
     the nearest first,
     and the list @('after') the characters after it."))
  (casing-context-case
   context
   :final-sigma (final-sigma-p before after ver)
   :after-soft-dotted (after-soft-dotted-p before ver)
   :more-above (more-above-p after ver)
   :before-dot (before-dot-p after ver)
   :after-i (after-i-p before ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define casing-condition-holds-p ((condition casing-condition-p)
                                  (before code-point-listp)
                                  (after code-point-listp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a condition on the context of a character is true,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A condition is a casing context
     or the negation of one
     (see @(tsee casing-condition))."))
  (b* (((casing-condition condition))
       (holds (casing-context-holds-p condition.context before after ver)))
    (if condition.negated
        (not holds)
      holds))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define casing-conditions-hold-p ((conditions casing-condition-listp)
                                  (before code-point-listp)
                                  (after code-point-listp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if all the conditions of a list
          on the context of a character are true,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The mappings of a line of @('SpecialCasing.txt') apply
     when all the conditions of the line are true.
     A list without conditions is true."))
  (or (endp conditions)
      (and (casing-condition-holds-p (car conditions) before after ver)
           (casing-conditions-hold-p (cdr conditions) before after ver)))
  :hooks nil

  ///

  (fty::deffixequiv casing-conditions-hold-p
    :hints (("Goal"
             :induct (casing-conditions-hold-p conditions before after ver)
             :expand ((casing-conditions-hold-p conditions before after ver)
                      (casing-conditions-hold-p
                       (casing-condition-list-fix conditions)
                       before after ver)
                      (casing-conditions-hold-p
                       conditions (code-point-list-fix before) after ver)
                      (casing-conditions-hold-p
                       conditions before (code-point-list-fix after) ver)
                      (casing-conditions-hold-p
                       conditions before after (version-fix ver)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection casing-context-theorems
  :short "The characters that the four casing contexts look for
          are not characters that they go past."
  :long
  (xdoc::topstring
   (xdoc::p
    "The contexts go past the characters
     whose @('Canonical_Combining_Class') is neither 0 nor 230.
     A character that has the @('Soft_Dotted') property has the class 0
     (see @(see soft-dotted-theorems)),
     and so has U+0049 LATIN CAPITAL LETTER I;
     U+0307 COMBINING DOT ABOVE has the class 230.
     See @(see casing-contexts) for why this matters
     to the regular expressions
     of [Unicode, Section 3.13.1, Table 3-17].")
   (xdoc::p
    "Since U+0307 has the class 230,
     a character in the context @('Before_Dot')
     is in the context @('More_Above')."))

  (defrule canonical-combining-class-of-u+0307-and-u+0049
    (and (equal (canonical-combining-class #x0307 ver) 230)
         (equal (canonical-combining-class #x0049 ver) 0))
    :enable (canonical-combining-class
             canonical-combining-class-map))

  (defrulel canonical-combining-class-when-u+0307
    (implies (equal (code-point-fix cp) #x0307)
             (equal (canonical-combining-class cp ver)
                    230))
    :enable (canonical-combining-class
             canonical-combining-class-map
             combining-class-map-lookup))

  (defrule more-above-p-when-before-dot-p
    (implies (before-dot-p after ver)
             (more-above-p after ver))
    :induct (before-dot-p after ver)
    :enable (before-dot-p
             more-above-p)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection casing-context-examples
  :short "Examples of the four casing contexts."
  :long
  (xdoc::topstring
   (xdoc::p
    "These hold in every supported version.
     The marks are
     U+0300 COMBINING GRAVE ACCENT and U+0301 COMBINING ACUTE ACCENT,
     whose combining class is 230,
     and U+0323 COMBINING DOT BELOW, whose class is 220.")
   (xdoc::ul
    (xdoc::li
     "@('More_Above'):
      a character followed by U+0300 is in it,
      and so is one followed by U+0323 and U+0300.
      A character followed by the letter a and U+0300 is not,
      and one followed by U+0323 alone is not.")
    (xdoc::li
     "@('Before_Dot'):
      a character followed by U+0307 is in it,
      and so is one followed by U+0323 and U+0307.
      A character followed by U+0301 and U+0307 is not:
      U+0301 has the class 230.")
    (xdoc::li
     "@('After_Soft_Dotted'):
      a character after the letter i is in it,
      and so is one after the letter i and U+0323.
      A character after the letter i and U+0301 is not,
      and one after U+0131 LATIN SMALL LETTER DOTLESS I is not.")
    (xdoc::li
     "@('After_I'):
      a character after the capital letter I is in it,
      and so is one after the capital letter I and U+0323.
      A character after the small letter i is not.")))

  (defrule more-above-p-examples
    (and (more-above-p '(#x0300) ver)
         (more-above-p '(#x0323 #x0300) ver)
         (not (more-above-p '(#x0061 #x0300) ver))
         (not (more-above-p '(#x0323) ver)))
    :rule-classes nil
    :enable (more-above-p
             canonical-combining-class
             canonical-combining-class-map))

  (defrule before-dot-p-examples
    (and (before-dot-p '(#x0307) ver)
         (before-dot-p '(#x0323 #x0307) ver)
         (not (before-dot-p '(#x0301 #x0307) ver)))
    :rule-classes nil
    :enable (before-dot-p
             canonical-combining-class
             canonical-combining-class-map))

  (defrule after-soft-dotted-p-examples
    (and (after-soft-dotted-p '(#x0069) ver)
         (after-soft-dotted-p '(#x0323 #x0069) ver)
         (not (after-soft-dotted-p '(#x0301 #x0069) ver))
         (not (after-soft-dotted-p '(#x0131) ver)))
    :rule-classes nil
    :enable (after-soft-dotted-p
             soft-dotted-p
             soft-dotted-ranges
             canonical-combining-class
             canonical-combining-class-map))

  (defrule after-i-p-examples
    (and (after-i-p '(#x0049) ver)
         (after-i-p '(#x0323 #x0049) ver)
         (not (after-i-p '(#x0069) ver)))
    :rule-classes nil
    :enable (after-i-p
             canonical-combining-class
             canonical-combining-class-map)))
