; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "emoji-sequences")

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ emoji-qualification
  :parents (emoji-sequences)
  :short "Fully-qualified, minimally-qualified and unqualified emoji."
  :long
  (xdoc::topstring
   (xdoc::p
    "An emoji character without the @('Emoji_Presentation') property
     is shown as text by default,
     and U+FE0F VARIATION SELECTOR-16 after it
     asks for its emoji presentation (see @(see emoji)).
     So an emoji can be written with or without some U+FE0F.
     [UTS #51, ED-17a to ED-19] tells the forms apart:")
   (xdoc::ul
    (xdoc::li
     "A qualified emoji character is an emoji character in a string
      that has the @('Emoji_Presentation') property,
      or that is the first code point of an emoji modifier sequence
      or of an emoji presentation sequence [UTS #51, ED-17a]:
      see @(tsee qualified-emoji-character-p).")
    (xdoc::li
     "A fully-qualified emoji is an emoji sequence
      whose emoji characters are all qualified [UTS #51, ED-18]:
      see @(tsee fully-qualified-emoji-p).
      A qualified emoji character alone is one.")
    (xdoc::li
     "A minimally-qualified emoji is an emoji sequence
      whose first code point is qualified
      and that is not fully qualified [UTS #51, ED-18a]:
      see @(tsee minimally-qualified-emoji-p).")
    (xdoc::li
     "An unqualified emoji is an emoji sequence
      that is neither [UTS #51, ED-19]:
      see @(tsee unqualified-emoji-p)."))
   (xdoc::p
    "For example, U+263A WHITE SMILING FACE alone is unqualified,
     and followed by U+FE0F it is fully qualified.
     The eye in a speech bubble,
     U+1F441 U+FE0F U+200D U+1F5E8 U+FE0F, is fully qualified;
     without its second U+FE0F it is minimally qualified,
     and without its first it is unqualified:
     see @(see emoji-qualification-examples).")
   (xdoc::p
    "The theorems of @(see emoji-qualification-theorems) say that
     every emoji sequence is of exactly one of the three kinds,
     that an emoji sequence is unqualified exactly when
     its first code point is not a qualified emoji character,
     and that every RGI emoji (see @(tsee rgi-emoji-p))
     is fully qualified.")
   (xdoc::p
    "The file @('emoji-test.txt') of [UTS #51] lists,
     for each version of Unicode,
     the RGI emoji and the forms of them without some U+FE0F,
     each with its status:
     component, fully-qualified, minimally-qualified or unqualified.
     The file defines the property @('RGI_Emoji_Qualification')
     [UTS #51, ED-28],
     which this library does not have as a function.
     The test @('emoji-test') checks every line of the file
     against the definitions above.
     The file also lists the twelve emoji keycap sequences
     without their U+FE0F, such as U+0031 U+20E3, as unqualified;
     an emoji keycap sequence has U+FE0F [UTS #51, ED-14c],
     so these are not emoji sequences,
     and the definitions give them no kind."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define qualified-emoji-character-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the first code point of a list of code points
          is a qualified emoji character, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji character (see @(tsee emoji-p))
     that has the @('Emoji_Presentation') property,
     or that is the first code point of an emoji modifier sequence
     (see @(tsee emoji-modifier-sequence-p)),
     or that is the first code point of an emoji presentation sequence
     (see @(tsee emoji-presentation-sequence-p))
     [UTS #51, ED-17a].
     The definition says that in the third case
     the code point does not have @('Emoji_Presentation');
     a code point that has it is qualified by the first case.
     Whether a code point is qualified depends on the code point after it,
     which is why the argument is the list
     from that code point to the end of the string."))
  (b* ((cps (code-point-list-fix cps)))
    (and (consp cps)
         (emoji-p (car cps) ver)
         (or (emoji-presentation-p (car cps) ver)
             (and (consp (cdr cps))
                  (or (emoji-modifier-sequence-p (list (car cps) (cadr cps))
                                                 ver)
                      (emoji-presentation-sequence-p
                       (list (car cps) (cadr cps))
                       ver))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define emoji-characters-qualified-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every emoji character of a list of code points
          is qualified, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee qualified-emoji-character-p).
     The code points that are not emoji characters,
     such as U+FE0F and U+200D, are not checked."))
  (or (endp cps)
      (and (or (not (emoji-p (car cps) ver))
               (qualified-emoji-character-p cps ver))
           (emoji-characters-qualified-p (cdr cps) ver)))
  :hooks nil

  ///

  (fty::deffixequiv emoji-characters-qualified-p
    :args ((cps code-point-listp) (ver versionp))
    :hints (("Goal"
             :induct (emoji-characters-qualified-p cps ver)
             :expand ((emoji-characters-qualified-p (code-point-list-fix cps)
                                                    ver))
             :in-theory (enable emoji-characters-qualified-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define fully-qualified-emoji-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a fully-qualified emoji,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji sequence (see @(tsee emoji-sequence-p))
     whose emoji characters are all qualified
     (see @(tsee emoji-characters-qualified-p)) [UTS #51, ED-18].
     The definition names also a qualified emoji character alone,
     which is an emoji sequence of this kind."))
  (and (emoji-sequence-p cps ver)
       (emoji-characters-qualified-p cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define minimally-qualified-emoji-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a minimally-qualified emoji,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji sequence (see @(tsee emoji-sequence-p))
     whose first code point is a qualified emoji character
     (see @(tsee qualified-emoji-character-p))
     and that is not fully qualified
     (see @(tsee fully-qualified-emoji-p)) [UTS #51, ED-18a]."))
  (and (emoji-sequence-p cps ver)
       (qualified-emoji-character-p cps ver)
       (not (emoji-characters-qualified-p cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define unqualified-emoji-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an unqualified emoji,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji sequence (see @(tsee emoji-sequence-p))
     that is neither fully qualified nor minimally qualified
     (see @(tsee fully-qualified-emoji-p)
     and @(tsee minimally-qualified-emoji-p)) [UTS #51, ED-19].
     The definition says an emoji,
     which in text is an emoji character or an emoji sequence
     [UTS #51, ED-1];
     an emoji character is an emoji core sequence [UTS #51, ED-15],
     and so an emoji sequence."))
  (and (emoji-sequence-p cps ver)
       (not (fully-qualified-emoji-p cps ver))
       (not (minimally-qualified-emoji-p cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection emoji-qualification-theorems
  :short "Every emoji sequence is of exactly one of the three kinds,
          it is unqualified exactly when its first code point
          is not a qualified emoji character,
          and every RGI emoji is fully qualified."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first code point of an emoji sequence is an emoji character:
     in every version, the regional indicators,
     the code points with @('Emoji_Modifier_Base'),
     and the digits, @('#') and @('*'), which start
     the emoji keycap sequences, are emoji characters.
     So when the emoji characters of an emoji sequence are all qualified,
     its first code point is qualified,
     and an emoji sequence is unqualified exactly when
     its first code point is not a qualified emoji character.")
   (xdoc::p
    "That every RGI emoji is fully qualified is proved by evaluation
     on the lists of the sequences of @('emoji-sequences.txt')
     and @('emoji-zwj-sequences.txt'), for each version;
     the basic emoji of one code point
     have the @('Emoji_Presentation') property
     (see @(see emoji-sequences-theorems)).
     A theorem of @(see emoji-sequences-theorems) says that
     every RGI emoji is an emoji sequence."))

  ;; The digits, # and * are emoji characters.

  (defrulel emoji-p-of-keycap-bases-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (emoji-p #x23 ver) (emoji-p #x2A ver)
           (emoji-p #x30 ver) (emoji-p #x31 ver) (emoji-p #x32 ver)
           (emoji-p #x33 ver) (emoji-p #x34 ver) (emoji-p #x35 ver)
           (emoji-p #x36 ver) (emoji-p #x37 ver) (emoji-p #x38 ver)
           (emoji-p #x39 ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrulel emoji-p-when-emoji-keycap-base-p
    (implies (emoji-keycap-base-p cp)
             (emoji-p cp ver))
    :enable (emoji-keycap-base-p code-point-fix)
    :use emoji-p-of-keycap-bases-at-version-fix
    :cases ((code-point-p cp)))

  ;; The first code point of an emoji sequence is an emoji character.

  (defrulel emoji-p-of-car-when-emoji-core-sequence-p
    (implies (emoji-core-sequence-p cps ver)
             (emoji-p (car cps) ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-keycap-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p))

  (defrulel emoji-p-of-car-when-emoji-tag-sequence-p
    (implies (emoji-tag-sequence-p cps ver)
             (emoji-p (car cps) ver))
    :enable (emoji-tag-sequence-p
             emoji-tag-base-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p))

  (defrulel consp-when-emoji-zwj-element-p
    (implies (emoji-zwj-element-p cps ver)
             (consp cps))
    :rule-classes :forward-chaining
    :enable (emoji-zwj-element-p
             emoji-core-sequence-p
             emoji-tag-sequence-p
             emoji-presentation-sequence-p
             emoji-keycap-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p))

  (defrulel car-of-car-of-zwj-split
    (implies (consp (car (zwj-split cps)))
             (equal (car (car (zwj-split cps)))
                    (code-point-fix (car cps))))
    :expand (zwj-split cps))

  (defrulel emoji-p-of-car-when-emoji-zwj-element-p
    (implies (emoji-zwj-element-p cps ver)
             (emoji-p (car cps) ver))
    :enable emoji-zwj-element-p)

  (defrulel emoji-p-of-car-when-emoji-zwj-sequence-p
    (implies (emoji-zwj-sequence-p cps ver)
             (emoji-p (car cps) ver))
    :enable emoji-zwj-sequence-p
    :use ((:instance emoji-p-of-car-when-emoji-zwj-element-p
                     (cps (car (zwj-split cps))))
          (:instance consp-when-emoji-zwj-element-p
                     (cps (car (zwj-split cps)))))
    :disable (emoji-p-of-car-when-emoji-zwj-element-p
              consp-when-emoji-zwj-element-p))

  (defrule emoji-p-of-car-when-emoji-sequence-p
    (implies (emoji-sequence-p cps ver)
             (emoji-p (car cps) ver))
    :enable emoji-sequence-p)

  ;; An emoji sequence is not empty.

  (defrulel consp-when-emoji-sequence-p
    (implies (emoji-sequence-p cps ver)
             (consp cps))
    :rule-classes :forward-chaining
    :enable (emoji-sequence-p
             emoji-core-sequence-p
             emoji-tag-sequence-p
             emoji-zwj-sequence-p
             zwj-split
             emoji-presentation-sequence-p
             emoji-keycap-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p))

  ;; The three kinds.

  (defrulel qualified-emoji-character-p-when-emoji-characters-qualified-p
    (implies (and (emoji-characters-qualified-p cps ver)
                  (consp cps)
                  (emoji-p (car cps) ver))
             (qualified-emoji-character-p cps ver))
    :expand (emoji-characters-qualified-p cps ver))

  (defrule emoji-sequence-of-one-kind
    (implies (emoji-sequence-p cps ver)
             (and (or (fully-qualified-emoji-p cps ver)
                      (minimally-qualified-emoji-p cps ver)
                      (unqualified-emoji-p cps ver))
                  (not (and (fully-qualified-emoji-p cps ver)
                            (minimally-qualified-emoji-p cps ver)))
                  (not (and (fully-qualified-emoji-p cps ver)
                            (unqualified-emoji-p cps ver)))
                  (not (and (minimally-qualified-emoji-p cps ver)
                            (unqualified-emoji-p cps ver)))))
    :rule-classes nil
    :enable (fully-qualified-emoji-p
             minimally-qualified-emoji-p
             unqualified-emoji-p))

  (defruled unqualified-emoji-p-alt-def
    (equal (unqualified-emoji-p cps ver)
           (and (emoji-sequence-p cps ver)
                (not (qualified-emoji-character-p cps ver))))
    :enable (unqualified-emoji-p
             fully-qualified-emoji-p
             minimally-qualified-emoji-p)
    :use ((:instance
           qualified-emoji-character-p-when-emoji-characters-qualified-p)
          (:instance emoji-p-of-car-when-emoji-sequence-p))
    :disable (qualified-emoji-character-p-when-emoji-characters-qualified-p
              emoji-p-of-car-when-emoji-sequence-p)
    :cases ((consp cps)))

  ;; Every RGI emoji is fully qualified.

  (local
   (std::deflist qualified-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (emoji-characters-qualified-p x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full list.

  (defrulel rgi-sequences-qualified
    (b* ((ver (version-fix ver)))
      (and (qualified-listp (basic-emoji-sequences ver) ver)
           (qualified-listp (emoji-keycap-sequences ver) ver)
           (qualified-listp (rgi-emoji-modifier-sequences ver) ver)
           (qualified-listp (rgi-emoji-flag-sequences ver) ver)
           (qualified-listp (rgi-emoji-tag-sequences ver) ver)
           (qualified-listp (rgi-emoji-zwj-sequences ver) ver)))
    :enable (basic-emoji-sequences
             emoji-keycap-sequences
             rgi-emoji-modifier-sequences
             rgi-emoji-flag-sequences
             rgi-emoji-tag-sequences
             rgi-emoji-zwj-sequences
             version-fix-in-terms-of-version-case)
    :disable qualified-listp-of-cons)

  (defrulel emoji-characters-qualified-p-of-one-presentation
    (implies (and (consp cps)
                  (not (consp (cdr cps)))
                  (emoji-presentation-p (car cps) ver))
             (emoji-characters-qualified-p cps ver))
    :expand ((emoji-characters-qualified-p cps ver)
             (emoji-characters-qualified-p (cdr cps) ver))
    :enable qualified-emoji-character-p)

  (defrulel emoji-characters-qualified-p-when-member
    (implies (and (member-equal (code-point-list-fix cps) sequences)
                  (qualified-listp sequences (version-fix ver)))
             (emoji-characters-qualified-p cps ver))
    :use (:instance
          emoji-characters-qualified-p-when-member-equal-of-qualified-listp
          (acl2::a (code-point-list-fix cps))
          (x sequences)
          (ver (version-fix ver))))

  (defrulel emoji-characters-qualified-p-when-not-consp
    (implies (not (consp cps))
             (emoji-characters-qualified-p cps ver))
    :enable emoji-characters-qualified-p)

  (defrulel emoji-presentation-p-when-basic-emoji-character
    (implies (code-point-in-ranges-p cp (basic-emoji-character-ranges ver))
             (emoji-presentation-p cp ver))
    :enable (basic-emoji-character-ranges-in-terms-of-emoji-presentation
             emoji-presentation-p))

  (defrule fully-qualified-emoji-p-when-rgi-emoji-p
    (implies (rgi-emoji-p cps ver)
             (fully-qualified-emoji-p cps ver))
    :enable (fully-qualified-emoji-p
             rgi-emoji-p
             basic-emoji-p
             rgi-emoji-modifier-sequence-p
             rgi-emoji-flag-sequence-p
             rgi-emoji-tag-sequence-p
             rgi-emoji-zwj-sequence-p)
    :use (rgi-sequences-qualified
          (:instance emoji-characters-qualified-p-of-one-presentation
                     (cps (code-point-list-fix cps))))
    :disable member-equal-of-emoji-keycap-sequences))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection emoji-qualification-examples
  :short "Examples of the three kinds of emoji."
  :long
  (xdoc::topstring
   (xdoc::p
    "U+263A WHITE SMILING FACE does not have
     the @('Emoji_Presentation') property:
     alone it is unqualified, and followed by U+FE0F it is fully qualified.
     U+1F441 EYE and U+1F5E8 LEFT SPEECH BUBBLE do not have it either;
     joined by U+200D, they are the eye in a speech bubble.
     With a U+FE0F after each, it is fully qualified;
     with a U+FE0F after the eye only, it is minimally qualified;
     with a U+FE0F after the speech bubble only, it is unqualified.
     The keycap of the digit one, U+0031 U+FE0F U+20E3,
     is fully qualified;
     without U+FE0F it is not an emoji sequence.
     These are lines of @('emoji-test.txt'),
     which gives them the same kinds,
     but for the keycap without U+FE0F, which it lists as unqualified."))

  (defrulel emoji-qualification-examples-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (unqualified-emoji-p '(#x263A) ver)
           (fully-qualified-emoji-p '(#x263A #xFE0F) ver)
           (fully-qualified-emoji-p '(#x1F441 #xFE0F #x200D #x1F5E8 #xFE0F)
                                    ver)
           (minimally-qualified-emoji-p '(#x1F441 #xFE0F #x200D #x1F5E8)
                                        ver)
           (unqualified-emoji-p '(#x1F441 #x200D #x1F5E8 #xFE0F) ver)
           (fully-qualified-emoji-p '(#x31 #xFE0F #x20E3) ver)
           (not (emoji-sequence-p '(#x31 #x20E3) ver))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule emoji-qualification-examples
    (and (unqualified-emoji-p '(#x263A) ver)
         (fully-qualified-emoji-p '(#x263A #xFE0F) ver)
         (fully-qualified-emoji-p '(#x1F441 #xFE0F #x200D #x1F5E8 #xFE0F)
                                  ver)
         (minimally-qualified-emoji-p '(#x1F441 #xFE0F #x200D #x1F5E8)
                                      ver)
         (unqualified-emoji-p '(#x1F441 #x200D #x1F5E8 #xFE0F) ver)
         (fully-qualified-emoji-p '(#x31 #xFE0F #x20E3) ver)
         (not (emoji-sequence-p '(#x31 #x20E3) ver)))
    :rule-classes nil
    :use emoji-qualification-examples-at-version-fix))
