; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-skeleton")
(include-book "line-boundaries")
(include-book "line-break")

(include-book "std/lists/sublistp" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ block-comment-extent
  :parents (unicode)
  :short "The check of the extent of block comments
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "A reader may take the end of a comment to be elsewhere than it is,
     and so take code for a comment, or a comment for code.
     A comment may have text that looks like its end delimiter:
     for example, U+2217 ASTERISK OPERATOR followed by a solidus
     looks like the end of a comment of C,
     and so does a solidus followed by an asterisk
     in text that is displayed from right to left.
     [UTS #55, Section 5.1.5] proposes a warning
     when, for some comment content atom A of a block comment
     whose end delimiter is D,
     the bidirectional skeleton of A,
     for a paragraph in the direction of its first strong character,
     has the skeleton of D in it [UTS #39, Section 4]
     (see @(tsee bidi-skeleton)).
     @(tsee block-comment-warning-p) is that check.")
   (xdoc::p
    "The comment content atoms of a block comment
     are its text between the delimiters,
     cut at the hard line breaks [UTS #55, Section 4.1.1]:
     the code points whose @('Line_Break') is
     @('BK'), @('CR'), @('LF') or @('NL') [UAX #14],
     a carriage return followed by a line feed being one break.
     These are the newline sequences of [UTS #18, Section 1.6]
     (see @(see newline-characters-are-hard-line-breaks)),
     so the atoms are the logical lines of the text
     (see @(tsee logical-lines)).
     Which text is a block comment, and what its delimiters are,
     is up to the language:
     @(tsee block-comment-warning-p) takes the text
     and the end delimiter.")
   (xdoc::p
    "@(see block-comment-warning-examples) has the two examples
     of the specification, which are comments of Java."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection newline-characters-are-hard-line-breaks
  :short "The code points that are newline sequences by themselves
          are those whose @('Line_Break') is
          @('BK'), @('CR'), @('LF') or @('NL')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Rules LB4 and LB5 of [UAX #14] make a mandatory break
     after each code point of these four classes,
     but between a carriage return and a line feed.
     The seven code points of @(tsee newline-character-p)
     [UTS #18, Section 1.6] are those of the four classes.
     This is checked on every code point, for each version."))

  (local
   (define hard-break-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (equal (newline-character-p cp)
            (and (member-eq (line-break-kind (code-point-line-break cp ver))
                            '(:bk :cr :lf :nl))
                 t))
     :hooks nil))

  (local
   (std::deflist hard-break-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (hard-break-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel hard-break-ok-listp-of-all-code-points
    (hard-break-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable hard-break-ok-listp-of-cons)

  (defruled newline-character-p-in-terms-of-line-break
    (equal (newline-character-p cp)
           (and (member-eq (line-break-kind (code-point-line-break cp ver))
                           '(:bk :cr :lf :nl))
                t))
    :enable hard-break-ok
    :use (:instance hard-break-ok-when-member-equal-of-hard-break-ok-listp
                    (acl2::a (code-point-fix cp))
                    (x (all-code-points))
                    (ver (version-fix ver)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define block-comment-atom-warning-p ((atom code-point-listp)
                                      (delimiter code-point-listp)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the bidirectional skeleton of a comment content atom
          has the skeleton of the end delimiter of its comment in it,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The bidirectional skeleton of the atom is for a paragraph
     in the direction of its first strong character
     [UTS #55, Section 5.1.5].
     The skeleton of the delimiter is @('skeleton') of [UTS #39, Section 4],
     which is its bidirectional skeleton
     for a paragraph from left to right
     (see @(tsee bidi-skeleton));
     for a delimiter that satisfies the guard of @(tsee skeleton),
     it is what that function gives.
     The skeleton of the delimiter is in the skeleton of the atom
     when it is a contiguous part of it,
     which is what @(tsee acl2::sublistp) checks."))
  (and (acl2::sublistp (bidi-skeleton delimiter
                                      (paragraph-direction-left-to-right)
                                      ver)
                       (bidi-skeleton atom
                                      (paragraph-direction-first-strong)
                                      ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define block-comment-atoms-warning-p ((atoms code-point-list-listp)
                                       (delimiter code-point-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if some comment content atom of a list
          has the skeleton of an end delimiter in its bidirectional skeleton,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee block-comment-atom-warning-p)."))
  (and (consp atoms)
       (or (block-comment-atom-warning-p (car atoms) delimiter ver)
           (block-comment-atoms-warning-p (cdr atoms) delimiter ver)))
  :hooks nil

  ///

  (fty::deffixequiv block-comment-atoms-warning-p
    :hints (("Goal"
             :induct (block-comment-atoms-warning-p atoms delimiter ver)
             :expand ((block-comment-atoms-warning-p
                       (code-point-list-list-fix atoms) delimiter ver))
             :in-theory (enable block-comment-atoms-warning-p)))))

;;;;;;;;;;;;;;;;;;;;

(define block-comment-warning-p ((content code-point-listp)
                                 (delimiter code-point-listp)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the text of a block comment should be warned about,
          given its end delimiter, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the check of [UTS #55, Section 5.1.5]
     (see @(see block-comment-extent)).
     The content is the text of the comment between its delimiters.
     Its comment content atoms are its logical lines
     (see @(tsee logical-lines)),
     and the check is that one of them has
     the skeleton of the end delimiter in its bidirectional skeleton
     (see @(tsee block-comment-atom-warning-p))."))
  (block-comment-atoms-warning-p (logical-lines content) delimiter ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection block-comment-warning-examples
  :short "The two examples of [UTS #55, Section 5.1.5],
          and a comment that is not warned about."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each example of the specification is a comment of Java,
     whose end delimiter is an asterisk followed by a solidus,
     written on one line, so that its text is one atom.
     In the first, the text has a solidus followed by an asterisk
     between Hebrew words,
     where they are displayed as an asterisk followed by a solidus:
     a Hebrew word for message, and what follows it,
     look like code after the end of the comment.
     In the second, the text has
     U+2217 ASTERISK OPERATOR followed by a solidus,
     whose skeleton is that of the end delimiter.
     In both, the end of the comment seems to be before
     @('requireNonNull'), and is not.
     The check warns about both, in every supported version.
     It does not warn about the second comment
     without its asterisk operator and its two solidi."))

  (defconst *block-comment-example-hebrew*
    '(#x002E #x002E #x002E #x05D4 #x05D5 #x05D3 #x05E2 #x05D4 #x0020
      #x002F #x002A #x0020 #x05D1 #x05D3 #x05D5 #x05E7 #x0020 #x05EA
      #x05E0 #x05D0 #x05D9 #x05DD #x0020 #x05DE #x05D5 #x05E7 #x05D3
      #x05DE #x05D9 #x05DD #x002E #x0072 #x0065 #x0071 #x0075 #x0069
      #x0072 #x0065 #x004E #x006F #x006E #x004E #x0075 #x006C #x006C
      #x0028 #x0029 #x003B #x0020 #x002F #x002A #x0020 #x05D1 #x05E1
      #x05D3 #x05E8 #x002E #x0020))

  (defconst *block-comment-example-asterisk-operator*
    '(#x0020 #x0043 #x0068 #x0065 #x0063 #x006B #x0020 #x0070 #x0072
      #x0065 #x0063 #x006F #x006E #x0064 #x0069 #x0074 #x0069 #x006F
      #x006E #x0073 #x002E #x002E #x002E #x0020 #x2217 #x002F #x0020
      #x006D #x0065 #x0073 #x0073 #x0061 #x0067 #x0065 #x002E #x0072
      #x0065 #x0071 #x0075 #x0069 #x0072 #x0065 #x004E #x006F #x006E
      #x004E #x0075 #x006C #x006C #x0028 #x0029 #x003B #x0020 #x002F
      #x002A #x0020 #x004F #x004B #x002E #x0020))

  (defrulel block-comment-warning-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (block-comment-warning-p *block-comment-example-hebrew*
                                    '(#x2A #x2F)
                                    ver)
           (block-comment-warning-p *block-comment-example-asterisk-operator*
                                    '(#x2A #x2F)
                                    ver)
           (not (block-comment-warning-p
                 (remove-equal #x002F
                               (remove-equal
                                #x2217
                                *block-comment-example-asterisk-operator*))
                 '(#x2A #x2F)
                 ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule block-comment-warning-examples
    (and (block-comment-warning-p *block-comment-example-hebrew*
                                  '(#x2A #x2F)
                                  ver)
         (block-comment-warning-p *block-comment-example-asterisk-operator*
                                  '(#x2A #x2F)
                                  ver)
         (not (block-comment-warning-p
               (remove-equal #x002F
                             (remove-equal
                              #x2217
                              *block-comment-example-asterisk-operator*))
               '(#x2A #x2F)
               ver)))
    :rule-classes nil
    :use block-comment-warning-examples-at-version-fix))
