; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "emoji")
(include-book "variation-sequences")

(include-book "data/v16.0.0/emoji-sequences")
(include-book "data/v17.0.0/emoji-sequences")
(include-book "data/v18.0.0/emoji-sequences")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ emoji-sequences
  :parents (unicode)
  :short "Emoji sequences, and the emoji that are recommended
          for general interchange."
  :long
  (xdoc::topstring
   (xdoc::p
    "Many emoji are sequences of several code points
     [UTS #51, Section 1.4.5].
     An emoji character is a code point with the @('Emoji') property
     (see @(see emoji)), and an emoji sequence is one of these:")
   (xdoc::ul
    (xdoc::li
     "An emoji presentation sequence: an emoji character
      followed by U+FE0F VARIATION SELECTOR-16,
      which asks for its emoji presentation [UTS #51, ED-9a].")
    (xdoc::li
     "An emoji modifier sequence: a character
      with the @('Emoji_Modifier_Base') property
      followed by one of the five skin tone modifiers [UTS #51, ED-13].")
    (xdoc::li
     "An emoji flag sequence: two regional indicators [UTS #51, ED-14].")
    (xdoc::li
     "An emoji tag sequence: an emoji character,
      emoji modifier sequence or emoji presentation sequence,
      followed by tag characters from U+E0020 TAG SPACE
      to U+E007E TAG TILDE, and by U+E007F CANCEL TAG [UTS #51, ED-14a].
      The flags of England, Scotland and Wales are of this kind.")
    (xdoc::li
     "An emoji keycap sequence: a digit, @('#') or @('*'),
      followed by U+FE0F and by U+20E3 COMBINING ENCLOSING KEYCAP
      [UTS #51, ED-14c].")
    (xdoc::li
     "An emoji ZWJ sequence: two or more of the above,
      or emoji characters,
      with U+200D ZERO WIDTH JOINER (ZWJ) between each two
      [UTS #51, ED-15a and ED-16].
      The family emoji, for example, are of this kind."))
   (xdoc::p
    "An emoji core sequence [UTS #51, ED-15] is
     an emoji character or one of the sequences above
     but the tag and ZWJ sequences.")
   (xdoc::p
    "Not every emoji sequence is meant to be shown as one emoji.
     The ones that are recommended for general interchange (RGI)
     are those that the files @('emoji-sequences.txt')
     and @('emoji-zwj-sequences.txt') of [UTS #51] list,
     in six sets [UTS #51, ED-20 to ED-25]:
     the basic emoji, which are emoji characters
     and emoji presentation sequences;
     the emoji keycap sequences;
     and the RGI emoji modifier, flag, tag and ZWJ sequences.
     Together they are the RGI emoji set [UTS #51, ED-27].
     These files are not part of the Unicode Character Database;
     the Unicode Consortium publishes them with [UTS #51],
     for each version of Unicode.
     We take them for each supported version.")
   (xdoc::p
    "The theorems in @(see emoji-sequences-theorems)
     check the sets against the definitions,
     and show that each RGI emoji, each emoji core sequence
     and each emoji tag sequence is one extended grapheme cluster
     (see @(see grapheme-cluster-boundaries)).
     [UTS #51, ED-17] says that every emoji sequence is
     one grapheme cluster, but that is not so for every ZWJ sequence:
     see @(tsee emoji-zwj-sequence-p)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-presentation-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji presentation sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji character followed by U+FE0F VARIATION SELECTOR-16
     [UTS #51, ED-9a].
     [UTS #51] calls valid only those
     that are emoji variation sequences
     (see @(tsee emoji-variation-sequence-p))."))
  (and (consp cps)
       (consp (cdr cps))
       (endp (cddr cps))
       (emoji-p (car cps) ver)
       (equal (code-point-fix (cadr cps)) #xFE0F))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-modifier-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji modifier sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a code point with the @('Emoji_Modifier_Base') property
     followed by one with the @('Emoji_Modifier') property
     [UTS #51, ED-11 to ED-13]."))
  (and (consp cps)
       (consp (cdr cps))
       (endp (cddr cps))
       (emoji-modifier-base-p (car cps) ver)
       (emoji-modifier-p (cadr cps) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-flag-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji flag sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is two regional indicators [UTS #51, ED-14].
     [UTS #51] calls valid only those
     that are RGI emoji flag sequences
     (see @(tsee rgi-emoji-flag-sequence-p))."))
  (and (consp cps)
       (consp (cdr cps))
       (endp (cddr cps))
       (regional-indicator-p (car cps) ver)
       (regional-indicator-p (cadr cps) ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-keycap-base-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is a digit, @('#') or @('*')."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that start
     an emoji keycap sequence [UTS #51, ED-14c]."))
  (and (member (code-point-fix cp)
               '(#x23 #x2A #x30 #x31 #x32 #x33 #x34 #x35 #x36 #x37 #x38 #x39))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define emoji-keycap-sequence-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji keycap sequence."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a digit, @('#') or @('*'),
     followed by U+FE0F VARIATION SELECTOR-16
     and U+20E3 COMBINING ENCLOSING KEYCAP [UTS #51, ED-14c].
     It is the same in every version of Unicode."))
  (b* ((cps (code-point-list-fix cps)))
    (and (consp cps)
         (emoji-keycap-base-p (car cps))
         (equal (cdr cps) '(#xFE0F #x20E3))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-core-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji core sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji character alone,
     an emoji presentation sequence, an emoji keycap sequence,
     an emoji modifier sequence or an emoji flag sequence
     [UTS #51, ED-15]."))
  (b* ((cps (code-point-list-fix cps)))
    (or (and (consp cps)
             (endp (cdr cps))
             (emoji-p (car cps) ver))
        (emoji-presentation-sequence-p cps ver)
        (emoji-keycap-sequence-p cps)
        (emoji-modifier-sequence-p cps ver)
        (emoji-flag-sequence-p cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define tag-spec-and-end-p ((cps code-point-listp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a tag specification
          followed by the end of the tag."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, one or more of the code points
     U+E0020 TAG SPACE to U+E007E TAG TILDE,
     followed by U+E007F CANCEL TAG,
     and nothing after it:
     the @('tag_spec') and @('tag_end') of [UTS #51, ED-14a]."))
  (b* (((unless (consp cps)) nil)
       (cp (code-point-fix (car cps)))
       ((unless (and (<= #xE0020 cp) (<= cp #xE007E))) nil))
    (or (equal (code-point-list-fix (cdr cps)) '(#xE007F))
        (tag-spec-and-end-p (cdr cps))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define emoji-tag-base-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points can start an emoji tag sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji character alone,
     an emoji modifier sequence or an emoji presentation sequence:
     the @('tag_base') of [UTS #51, ED-14a].
     It has one or two code points."))
  (b* ((cps (code-point-list-fix cps)))
    (or (and (consp cps)
             (endp (cdr cps))
             (emoji-p (car cps) ver))
        (emoji-modifier-sequence-p cps ver)
        (emoji-presentation-sequence-p cps ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define emoji-tag-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji tag sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a tag base, followed by a tag specification
     and the end of the tag [UTS #51, ED-14a]:
     see @(tsee emoji-tag-base-p) and @(tsee tag-spec-and-end-p).
     A tag base has one or two code points,
     so we try both.
     [UTS #51] calls valid only those that its Annex C describes;
     the RGI emoji tag sequences
     (see @(tsee rgi-emoji-tag-sequence-p)) are some of them."))
  (b* ((cps (code-point-list-fix cps)))
    (and (consp cps)
         (or (and (emoji-tag-base-p (list (car cps)) ver)
                  (tag-spec-and-end-p (cdr cps)))
             (and (consp (cdr cps))
                  (emoji-tag-base-p (list (car cps) (cadr cps)) ver)
                  (tag-spec-and-end-p (cddr cps))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-zwj-element-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji ZWJ element,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji core sequence or an emoji tag sequence
     [UTS #51, ED-15a]: what can be joined in an emoji ZWJ sequence."))
  (or (emoji-core-sequence-p cps ver)
      (emoji-tag-sequence-p cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist emoji-zwj-element-listp (x ver)
  :guard (and (code-point-list-listp x)
              (versionp ver))
  :short "Check if every list in a list of lists of code points
          is an emoji ZWJ element, in a version of Unicode."
  (emoji-zwj-element-p x ver)
  ///
  (defrule emoji-zwj-element-listp-of-version-fix
    (equal (emoji-zwj-element-listp x (version-fix ver))
           (emoji-zwj-element-listp x ver))
    :induct (emoji-zwj-element-listp x ver)
    :enable emoji-zwj-element-listp))

;;;;;;;;;;;;;;;;;;;;

(define zwj-split ((cps code-point-listp))
  :returns (pieces code-point-list-listp)
  :short "Split a list of code points
          at each U+200D ZERO WIDTH JOINER (ZWJ)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The joiners are dropped.
     A list with @($n$) joiners gives @($n+1$) pieces,
     some of which may be empty."))
  (b* (((when (endp cps)) (list nil))
       (cp (code-point-fix (car cps)))
       (pieces (zwj-split (cdr cps)))
       ((when (equal cp #x200D)) (cons nil pieces)))
    (cons (cons cp (car pieces)) (cdr pieces)))
  :hooks (:fix)

  ///

  (defrule consp-of-zwj-split
    (consp (zwj-split cps))
    :rule-classes :type-prescription))

;;;;;;;;;;;;;;;;;;;;

(define emoji-zwj-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji ZWJ sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is two or more emoji ZWJ elements,
     with U+200D ZERO WIDTH JOINER between each two
     [UTS #51, ED-16].
     No emoji ZWJ element has U+200D in it
     (see @(see emoji-sequences-theorems)),
     so the elements are the pieces of the list between the joiners.")
   (xdoc::p
    "[UTS #51, ED-17] says that every emoji sequence
     is one extended grapheme cluster,
     but some ZWJ sequences are not:
     rule GB11 of [UAX #29] keeps a joiner and what follows it together
     only when what follows is a pictograph
     and the element before the joiner ends with one.
     For example, two flags joined by U+200D
     are two grapheme clusters, and so are
     U+0031 DIGIT ONE, U+200D and U+0032 DIGIT TWO:
     see @(see emoji-sequences-theorems).
     The RGI emoji ZWJ sequences are all one grapheme cluster."))
  (b* ((pieces (zwj-split cps)))
    (and (consp (cdr pieces))
         (emoji-zwj-element-listp pieces ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an emoji core sequence,
     an emoji ZWJ sequence or an emoji tag sequence
     [UTS #51, ED-17]."))
  (or (emoji-core-sequence-p cps ver)
      (emoji-zwj-sequence-p cps ver)
      (emoji-tag-sequence-p cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define basic-emoji-character-ranges ((ver versionp))
  :returns (ranges range-listp)
  :short "The ranges of the code points that are basic emoji alone,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the code points that the file @('emoji-sequences.txt')
     lists, each one alone, as @('Basic_Emoji') [UTS #51, ED-20]."))
  (version-case ver
                :v16.0.0 *basic-emoji-characters-v16.0.0*
                :v17.0.0 *basic-emoji-characters-v17.0.0*
                :v18.0.0 *basic-emoji-characters-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-emoji-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The basic emoji of more than one code point,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-sequences.txt')
     lists as @('Basic_Emoji') [UTS #51, ED-20],
     in the order of the file."))
  (version-case ver
                :v16.0.0 *basic-emoji-sequences-v16.0.0*
                :v17.0.0 *basic-emoji-sequences-v17.0.0*
                :v18.0.0 *basic-emoji-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define basic-emoji-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a basic emoji,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is in the basic emoji set [UTS #51, ED-20]:
     see @(tsee basic-emoji-character-ranges)
     and @(tsee basic-emoji-sequences).
     This is the property of strings @('Basic_Emoji')."))
  (b* ((cps (code-point-list-fix cps)))
    (or (and (consp cps)
             (endp (cdr cps))
             (code-point-in-ranges-p (car cps)
                                     (basic-emoji-character-ranges ver)))
        (and (member-equal cps (basic-emoji-sequences ver))
             t)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-keycap-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The emoji keycap sequences that UTS #51 lists,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-sequences.txt')
     lists as @('Emoji_Keycap_Sequence') [UTS #51, ED-21],
     in the order of the file.
     They are all the emoji keycap sequences:
     see @(see emoji-sequences-theorems)."))
  (version-case ver
                :v16.0.0 *emoji-keycap-sequences-v16.0.0*
                :v17.0.0 *emoji-keycap-sequences-v17.0.0*
                :v18.0.0 *emoji-keycap-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-modifier-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The RGI emoji modifier sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-sequences.txt')
     lists as @('RGI_Emoji_Modifier_Sequence') [UTS #51, ED-22],
     in the order of the file."))
  (version-case ver
                :v16.0.0 *rgi-emoji-modifier-sequences-v16.0.0*
                :v17.0.0 *rgi-emoji-modifier-sequences-v17.0.0*
                :v18.0.0 *rgi-emoji-modifier-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-modifier-sequence-p ((cps code-point-listp)
                                       (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an RGI emoji modifier sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the property of strings @('RGI_Emoji_Modifier_Sequence')."))
  (and (member-equal (code-point-list-fix cps)
                     (rgi-emoji-modifier-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-flag-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The RGI emoji flag sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-sequences.txt')
     lists as @('RGI_Emoji_Flag_Sequence') [UTS #51, ED-23],
     in the order of the file.
     They are the valid emoji flag sequences [UTS #51, ED-14]."))
  (version-case ver
                :v16.0.0 *rgi-emoji-flag-sequences-v16.0.0*
                :v17.0.0 *rgi-emoji-flag-sequences-v17.0.0*
                :v18.0.0 *rgi-emoji-flag-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-flag-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an RGI emoji flag sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the property of strings @('RGI_Emoji_Flag_Sequence')."))
  (and (member-equal (code-point-list-fix cps)
                     (rgi-emoji-flag-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-tag-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The RGI emoji tag sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-sequences.txt')
     lists as @('RGI_Emoji_Tag_Sequence') [UTS #51, ED-24],
     in the order of the file:
     the flags of England, Scotland and Wales."))
  (version-case ver
                :v16.0.0 *rgi-emoji-tag-sequences-v16.0.0*
                :v17.0.0 *rgi-emoji-tag-sequences-v17.0.0*
                :v18.0.0 *rgi-emoji-tag-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-tag-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an RGI emoji tag sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the property of strings @('RGI_Emoji_Tag_Sequence')."))
  (and (member-equal (code-point-list-fix cps)
                     (rgi-emoji-tag-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-zwj-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The RGI emoji ZWJ sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('emoji-zwj-sequences.txt')
     lists as @('RGI_Emoji_ZWJ_Sequence') [UTS #51, ED-25],
     in the order of the file."))
  (version-case ver
                :v16.0.0 *rgi-emoji-zwj-sequences-v16.0.0*
                :v17.0.0 *rgi-emoji-zwj-sequences-v17.0.0*
                :v18.0.0 *rgi-emoji-zwj-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-zwj-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an RGI emoji ZWJ sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the property of strings @('RGI_Emoji_ZWJ_Sequence')."))
  (and (member-equal (code-point-list-fix cps)
                     (rgi-emoji-zwj-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define rgi-emoji-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an RGI emoji,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is in the RGI emoji set [UTS #51, ED-27]:
     a basic emoji, an emoji keycap sequence that the file lists,
     or an RGI emoji modifier, flag, tag or ZWJ sequence.
     This is the property of strings @('RGI_Emoji')."))
  (or (basic-emoji-p cps ver)
      (and (member-equal (code-point-list-fix cps)
                         (emoji-keycap-sequences ver))
           t)
      (rgi-emoji-modifier-sequence-p cps ver)
      (rgi-emoji-flag-sequence-p cps ver)
      (rgi-emoji-tag-sequence-p cps ver)
      (rgi-emoji-zwj-sequence-p cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection emoji-sequences-theorems
  :short "The RGI emoji sets checked against the definitions,
          and the grapheme clusters of emoji sequences."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems about the sets are proved by evaluation on the lists,
     for each version; so adding a version checks them for that version.
     They say that:")
   (xdoc::ul
    (xdoc::li
     "The basic emoji of one code point are
      the code points with the @('Emoji_Presentation') property
      but the regional indicators,
      and the basic emoji of more than one code point are
      the emoji presentation sequences that are emoji variation sequences
      and whose first code point has neither
      the @('Emoji_Presentation') nor the @('Emoji_Component') property.
      This is what [UTS #51, ED-20] describes:
      the emoji characters with @('Emoji_Presentation'),
      the valid emoji presentation sequences
      of the characters without it,
      and none of the components that are not meant to be used alone,
      such as the regional indicators and the digits.")
    (xdoc::li
     "The emoji keycap sequences that the file lists
      are all the emoji keycap sequences [UTS #51, ED-21].")
    (xdoc::li
     "Each RGI emoji modifier, flag, tag and ZWJ sequence
      is an emoji modifier, flag, tag and ZWJ sequence
      [UTS #51, ED-22 to ED-25].")
    (xdoc::li
     "Each RGI emoji is an emoji sequence [UTS #51, ED-17]
      and one extended grapheme cluster
      (see @(see grapheme-cluster-boundaries))."))
   (xdoc::p
    "Other theorems hold for every sequence of a kind,
     whether it is in a set or not.
     Every emoji core sequence and every emoji tag sequence
     is one extended grapheme cluster:
     after its first code point, which is an emoji character
     or a regional indicator,
     each code point is a regional indicator after another one
     or has the @('Grapheme_Cluster_Break') value @('Extend'),
     so rules GB9 and GB12 of [UAX #29, Section 3.1.1]
     leave no boundary inside it.
     The facts about the properties that this needs
     are checked on every code point, for each version.")
   (xdoc::p
    "That does not hold for every emoji ZWJ sequence.
     Two examples show that some emoji ZWJ sequences
     are more than one grapheme cluster, in every supported version,
     although [UTS #51, ED-17] says that every emoji sequence is one:
     the flags of the United States and of the United Kingdom
     joined by U+200D,
     and U+0031 DIGIT ONE and U+0032 DIGIT TWO joined by U+200D,
     are two grapheme clusters each.")
   (xdoc::p
    "No emoji ZWJ element has U+200D ZERO WIDTH JOINER in it,
     which is why @(tsee emoji-zwj-sequence-p) can find the elements
     by splitting the list at the joiners."))

  ;; The basic emoji.

  (defruled basic-emoji-character-ranges-in-terms-of-emoji-presentation
    (equal (basic-emoji-character-ranges ver)
           (ranges-difference (emoji-presentation-ranges ver)
                              (regional-indicator-ranges ver)))
    :enable (basic-emoji-character-ranges
             emoji-presentation-ranges
             regional-indicator-ranges))

  (local
   (define basic-from-variation ((sequences code-point-list-listp)
                                 (ver versionp))
     :returns (basic code-point-list-listp)
     (b* (((when (endp sequences)) nil)
          (cps (code-point-list-fix (car sequences)))
          (rest (basic-from-variation (cdr sequences) ver))
          ((unless (and (consp cps)
                        (consp (cdr cps))
                        (equal (cadr cps) #xFE0F)
                        (not (emoji-presentation-p (car cps) ver))
                        (not (emoji-component-p (car cps) ver))))
           rest))
       (cons cps rest))
     :verify-guards :after-returns
     :hooks nil
     ///
     (defrule member-equal-of-basic-from-variation
       (implies (and (code-point-listp cps)
                     (code-point-list-listp sequences))
                (iff (member-equal cps (basic-from-variation sequences ver))
                     (and (member-equal cps sequences)
                          (consp cps)
                          (consp (cdr cps))
                          (equal (cadr cps) #xFE0F)
                          (not (emoji-presentation-p (car cps) ver))
                          (not (emoji-component-p (car cps) ver)))))
       :induct t)))

  (defrulel basic-emoji-sequences-same-set
    (b* ((from-variation (basic-from-variation
                          (emoji-variation-sequences ver)
                          (version-fix ver))))
      (and (subsetp-equal (basic-emoji-sequences ver) from-variation)
           (subsetp-equal from-variation (basic-emoji-sequences ver))))
    :enable (basic-emoji-sequences
             emoji-variation-sequences
             version-fix-in-terms-of-version-case)
    :disable (member-equal-of-basic-from-variation
              acl2::subsetp-of-cons))

  (defrulel member-equal-of-basic-emoji-sequences
    (iff (member-equal cps (basic-emoji-sequences ver))
         (member-equal cps (basic-from-variation
                            (emoji-variation-sequences ver)
                            (version-fix ver))))
    :disable member-equal-of-basic-from-variation)

  (defruledl code-point-list-fix-when-not-consp
    (implies (not (consp cps))
             (equal (code-point-list-fix cps) nil)))

  (defruled basic-emoji-p-alt-def
    (equal (basic-emoji-p cps ver)
           (b* ((cps (code-point-list-fix cps)))
             (or (and (consp cps)
                      (endp (cdr cps))
                      (emoji-presentation-p (car cps) ver)
                      (not (regional-indicator-p (car cps) ver)))
                 (and (emoji-variation-sequence-p cps ver)
                      (equal (cadr cps) #xFE0F)
                      (not (emoji-presentation-p (car cps) ver))
                      (not (emoji-component-p (car cps) ver))))))
    :enable (basic-emoji-p
             basic-emoji-character-ranges-in-terms-of-emoji-presentation
             emoji-presentation-p
             regional-indicator-p
             emoji-variation-sequence-p
             code-point-list-fix-when-not-consp))

  ;; The emoji keycap sequences.

  (defrulel emoji-keycap-sequences-are-the-twelve
    (equal (emoji-keycap-sequences ver)
           '((#x23 #xFE0F #x20E3)
             (#x2A #xFE0F #x20E3)
             (#x30 #xFE0F #x20E3)
             (#x31 #xFE0F #x20E3)
             (#x32 #xFE0F #x20E3)
             (#x33 #xFE0F #x20E3)
             (#x34 #xFE0F #x20E3)
             (#x35 #xFE0F #x20E3)
             (#x36 #xFE0F #x20E3)
             (#x37 #xFE0F #x20E3)
             (#x38 #xFE0F #x20E3)
             (#x39 #xFE0F #x20E3)))
    :enable emoji-keycap-sequences)

  (defrule member-equal-of-emoji-keycap-sequences
    (iff (member-equal (code-point-list-fix cps) (emoji-keycap-sequences ver))
         (emoji-keycap-sequence-p cps))
    :enable (emoji-keycap-sequence-p
             emoji-keycap-base-p))

  ;; No emoji ZWJ element has U+200D in it.

  (defrulel zero-width-joiner-is-not-an-emoji
    (and (not (emoji-p #x200D ver))
         (not (emoji-modifier-base-p #x200D ver))
         (not (emoji-modifier-p #x200D ver))
         (not (regional-indicator-p #x200D ver)))
    :enable (emoji-p
             emoji-ranges
             emoji-modifier-base-p
             emoji-modifier-base-ranges
             emoji-modifier-p
             emoji-modifier-ranges
             regional-indicator-p
             regional-indicator-ranges))

  (defrulel not-member-equal-of-zwj-when-tag-spec-and-end-p
    (implies (and (code-point-listp cps)
                  (tag-spec-and-end-p cps))
             (not (member-equal #x200D cps)))
    :induct (len cps)
    :enable (tag-spec-and-end-p len))

  (defruled not-member-equal-of-zwj-when-emoji-zwj-element-p
    (implies (and (code-point-listp cps)
                  (emoji-zwj-element-p cps ver))
             (not (member-equal #x200D cps)))
    :enable (emoji-zwj-element-p
             emoji-core-sequence-p
             emoji-tag-sequence-p
             emoji-tag-base-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p
             emoji-keycap-base-p))

  ;; The RGI emoji modifier, flag, tag and ZWJ sequences.

  (local
   (std::deflist mod-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (emoji-modifier-sequence-p x ver)))

  (local
   (std::deflist flag-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (emoji-flag-sequence-p x ver)))

  (local
   (std::deflist tag-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (emoji-tag-sequence-p x ver)))

  (local
   (std::deflist zwj-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (emoji-zwj-sequence-p x ver)))

  (defrulel rgi-sequences-of-their-kinds
    (and (mod-listp (rgi-emoji-modifier-sequences ver)
                         (version-fix ver))
         (flag-listp (rgi-emoji-flag-sequences ver) (version-fix ver))
         (tag-listp (rgi-emoji-tag-sequences ver) (version-fix ver))
         (zwj-listp (rgi-emoji-zwj-sequences ver) (version-fix ver)))
    :enable (rgi-emoji-modifier-sequences
             rgi-emoji-flag-sequences
             rgi-emoji-tag-sequences
             rgi-emoji-zwj-sequences
             version-fix-in-terms-of-version-case)
    :disable (mod-listp-of-cons
              flag-listp-of-cons
              tag-listp-of-cons
              zwj-listp-of-cons))

  (defrule emoji-modifier-sequence-p-when-rgi-emoji-modifier-sequence-p
    (implies (rgi-emoji-modifier-sequence-p cps ver)
             (emoji-modifier-sequence-p cps ver))
    :enable rgi-emoji-modifier-sequence-p
    :use (:instance emoji-modifier-sequence-p-when-member-equal-of-mod-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (rgi-emoji-modifier-sequences ver))
                    (ver (version-fix ver))))

  (defrule emoji-flag-sequence-p-when-rgi-emoji-flag-sequence-p
    (implies (rgi-emoji-flag-sequence-p cps ver)
             (emoji-flag-sequence-p cps ver))
    :enable rgi-emoji-flag-sequence-p
    :use (:instance emoji-flag-sequence-p-when-member-equal-of-flag-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (rgi-emoji-flag-sequences ver))
                    (ver (version-fix ver))))

  (defrule emoji-tag-sequence-p-when-rgi-emoji-tag-sequence-p
    (implies (rgi-emoji-tag-sequence-p cps ver)
             (emoji-tag-sequence-p cps ver))
    :enable rgi-emoji-tag-sequence-p
    :use (:instance emoji-tag-sequence-p-when-member-equal-of-tag-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (rgi-emoji-tag-sequences ver))
                    (ver (version-fix ver))))

  (defrule emoji-zwj-sequence-p-when-rgi-emoji-zwj-sequence-p
    (implies (rgi-emoji-zwj-sequence-p cps ver)
             (emoji-zwj-sequence-p cps ver))
    :enable rgi-emoji-zwj-sequence-p
    :use (:instance emoji-zwj-sequence-p-when-member-equal-of-zwj-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (rgi-emoji-zwj-sequences ver))
                    (ver (version-fix ver))))

  ;; Every RGI emoji is an emoji sequence.

  (defrulel emoji-core-sequence-p-when-one-emoji
    (implies (and (consp (code-point-list-fix cps))
                  (not (consp (cdr (code-point-list-fix cps))))
                  (emoji-p (car (code-point-list-fix cps)) ver))
             (emoji-core-sequence-p cps ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p))

  (defrulel emoji-core-sequence-p-when-presentation
    (implies (emoji-presentation-sequence-p cps ver)
             (emoji-core-sequence-p cps ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p))

  (defrulel emoji-core-sequence-p-when-keycap
    (implies (emoji-keycap-sequence-p cps)
             (emoji-core-sequence-p cps ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p))

  (defrulel emoji-core-sequence-p-when-modifier
    (implies (emoji-modifier-sequence-p cps ver)
             (emoji-core-sequence-p cps ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p))

  (defrulel emoji-core-sequence-p-when-flag
    (implies (emoji-flag-sequence-p cps ver)
             (emoji-core-sequence-p cps ver))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-flag-sequence-p
             emoji-keycap-sequence-p))

  (defrulel cadr-of-code-point-list-fix
    (implies (consp (cdr cps))
             (equal (cadr (code-point-list-fix cps))
                    (code-point-fix (cadr cps))))
    :expand ((code-point-list-fix cps)
             (code-point-list-fix (cdr cps))))

  (defrulel emoji-presentation-sequence-p-when-basic
    (implies (and (emoji-variation-sequence-p cps ver)
                  (equal (cadr (code-point-list-fix cps)) #xFE0F))
             (emoji-presentation-sequence-p cps ver))
    :enable emoji-presentation-sequence-p)

  (defrule emoji-sequence-p-when-rgi-emoji-p
    (implies (rgi-emoji-p cps ver)
             (emoji-sequence-p cps ver))
    :enable (rgi-emoji-p
             basic-emoji-p-alt-def
             emoji-sequence-p))

  ;; Every RGI emoji is one grapheme cluster.

  (defrule grapheme-clusters-of-one-code-point
    (implies (and (consp cps)
                  (not (consp (cdr cps))))
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (grapheme-clusters
             grapheme-clusters-from)
    :disable grapheme-clusters-from-in-terms-of-grapheme-pieces
    :expand ((code-point-list-fix cps)))

  (local
   (define one-cluster-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (equal (grapheme-clusters cps ver)
            (list (code-point-list-fix cps)))))

  (local
   (std::deflist one-cluster-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (one-cluster-p x ver)))

  (defrulel rgi-sequences-one-cluster
    (and (one-cluster-listp (basic-emoji-sequences ver) (version-fix ver))
         (one-cluster-listp (emoji-keycap-sequences ver) (version-fix ver))
         (one-cluster-listp (rgi-emoji-modifier-sequences ver)
                            (version-fix ver))
         (one-cluster-listp (rgi-emoji-flag-sequences ver)
                            (version-fix ver))
         (one-cluster-listp (rgi-emoji-tag-sequences ver)
                            (version-fix ver))
         (one-cluster-listp (rgi-emoji-zwj-sequences ver)
                            (version-fix ver)))
    :enable (basic-emoji-sequences
             emoji-keycap-sequences
             rgi-emoji-modifier-sequences
             rgi-emoji-flag-sequences
             rgi-emoji-tag-sequences
             rgi-emoji-zwj-sequences
             version-fix-in-terms-of-version-case)
    :disable (one-cluster-listp-of-cons
              emoji-keycap-sequences-are-the-twelve))

  (defrulel grapheme-clusters-when-member-equal-of-fix
    (implies (and (member-equal (code-point-list-fix cps) x)
                  (one-cluster-listp x (version-fix ver)))
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable one-cluster-p
    :use (:instance one-cluster-p-when-member-equal-of-one-cluster-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x x)
                    (ver (version-fix ver))))

  (defrulel nil-not-in-rgi-sequences
    (and (not (member-equal nil (basic-emoji-sequences ver)))
         (not (member-equal nil (emoji-keycap-sequences ver)))
         (not (member-equal nil (rgi-emoji-modifier-sequences ver)))
         (not (member-equal nil (rgi-emoji-flag-sequences ver)))
         (not (member-equal nil (rgi-emoji-tag-sequences ver)))
         (not (member-equal nil (rgi-emoji-zwj-sequences ver))))
    :enable (basic-emoji-sequences
             emoji-keycap-sequences
             rgi-emoji-modifier-sequences
             rgi-emoji-flag-sequences
             rgi-emoji-tag-sequences
             rgi-emoji-zwj-sequences)
    :disable emoji-keycap-sequences-are-the-twelve)

  (defrule grapheme-clusters-when-rgi-emoji-p
    (implies (rgi-emoji-p cps ver)
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (rgi-emoji-p
             basic-emoji-p
             rgi-emoji-modifier-sequence-p
             rgi-emoji-flag-sequence-p
             rgi-emoji-tag-sequence-p
             rgi-emoji-zwj-sequence-p)
    :disable (member-equal-of-emoji-keycap-sequences
              emoji-keycap-sequences-are-the-twelve
              member-equal-of-basic-emoji-sequences
              grapheme-clusters-in-terms-of-grapheme-pieces))

  ;; Every emoji core sequence and every emoji tag sequence is one grapheme
  ;; cluster.  The facts about Grapheme_Cluster_Break and
  ;; Indic_Conjunct_Break that this needs are checked on every code point,
  ;; for each version.

  (local
   (define emoji-extend-char-p ((cp code-point-p))
     :returns (yes/no booleanp)
     ;; U+FE0F, U+20E3, and the tag characters U+E0020 to U+E007F.
     (b* ((cp (code-point-fix cp)))
       (or (equal cp #xFE0F)
           (equal cp #x20E3)
           (and (<= #xE0020 cp) (<= cp #xE007F))))))

  (local
   (define emoji-cluster-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((value (code-point-grapheme-cluster-break cp ver))
          (kind (grapheme-cluster-break-kind value)))
       (and (or (not (emoji-p cp ver))
                (not (member-eq kind '(:control :cr :lf))))
            (or (not (emoji-keycap-base-p cp))
                (emoji-p cp ver))
            (or (not (or (emoji-extend-char-p cp)
                         (emoji-modifier-p cp ver)))
                (eq kind :extend))
            (or (not (regional-indicator-p cp ver))
                (and (equal value (grapheme-cluster-break-regional-indicator))
                     (not (equal (code-point-indic-conjunct-break cp ver)
                                 (indic-conjunct-break-consonant)))))))
     :hooks nil))

  (local
   (std::deflist emoji-cluster-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (emoji-cluster-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel emoji-cluster-ok-listp-of-all-code-points
    (emoji-cluster-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable emoji-cluster-ok-listp-of-cons)

  (defrulel emoji-cluster-facts
    (b* ((kind (grapheme-cluster-break-kind
                (code-point-grapheme-cluster-break cp ver))))
      (and (implies (emoji-p cp ver)
                    (and (not (equal kind :control))
                         (not (equal kind :cr))
                         (not (equal kind :lf))))
           (implies (emoji-keycap-base-p cp)
                    (emoji-p cp ver))
           (implies (emoji-extend-char-p cp)
                    (equal kind :extend))
           (implies (emoji-modifier-p cp ver)
                    (equal kind :extend))
           (implies (regional-indicator-p cp ver)
                    (equal (code-point-grapheme-cluster-break cp ver)
                           (grapheme-cluster-break-regional-indicator)))
           (implies (regional-indicator-p cp ver)
                    (not (equal (code-point-indic-conjunct-break cp ver)
                                (indic-conjunct-break-consonant))))))
    :enable emoji-cluster-ok
    :use (:instance emoji-cluster-ok-when-member-equal-of-emoji-cluster-ok-listp
                    (acl2::a (code-point-fix cp))
                    (acl2::x (all-code-points))
                    (ver (version-fix ver))))

  ;; A code point that is not Control, CR or LF,
  ;; followed by code points that are all Extend, is one cluster.

  (local
   (define all-extend-p ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (or (endp cps)
         (and (equal (grapheme-cluster-break-kind
                      (code-point-grapheme-cluster-break (car cps) ver))
                     :extend)
              (all-extend-p (cdr cps) ver)))
     :hooks nil))

  (defrulel grapheme-clusters-from-when-all-extend-p
    (implies (and (consp after)
                  (all-extend-p after ver))
             (equal (grapheme-clusters-from before after ver)
                    (list (code-point-list-fix after))))
    :induct (grapheme-clusters-from before after ver)
    :enable (all-extend-p
             grapheme-clusters-from
             grapheme-boundary-p
             grapheme-boundary-rule-at)
    :disable grapheme-clusters-from-in-terms-of-grapheme-pieces)

  (defrulel grapheme-clusters-when-all-extend-p-after-first
    (implies (and (consp cps)
                  (b* ((kind (grapheme-cluster-break-kind
                              (code-point-grapheme-cluster-break (car cps)
                                                                 ver))))
                    (and (not (equal kind :control))
                         (not (equal kind :cr))
                         (not (equal kind :lf))))
                  (all-extend-p (cdr cps) ver))
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (grapheme-clusters
             grapheme-clusters-from
             grapheme-boundary-p
             grapheme-boundary-rule-at)
    :disable (grapheme-clusters-from-in-terms-of-grapheme-pieces
              grapheme-clusters-of-one-code-point)
    :expand ((grapheme-clusters-from nil cps ver)
             (all-extend-p (cdr cps) ver)))

  (defrulel all-extend-p-of-cancel-tag
    (implies (equal (code-point-list-fix cps) '(#xE007F))
             (all-extend-p cps ver))
    :enable (all-extend-p emoji-extend-char-p)
    :expand ((code-point-list-fix cps)
             (code-point-list-fix (cdr cps))
             (all-extend-p cps ver)
             (all-extend-p (cdr cps) ver)))

  (defrulel all-extend-p-when-tag-spec-and-end-p
    (implies (tag-spec-and-end-p cps)
             (all-extend-p cps ver))
    :induct (tag-spec-and-end-p cps)
    :enable (tag-spec-and-end-p all-extend-p emoji-extend-char-p))

  (defrulel all-extend-p-of-keycap-end
    (implies (equal (code-point-list-fix cps) '(#xFE0F #x20E3))
             (all-extend-p cps ver))
    :enable (all-extend-p emoji-extend-char-p)
    :expand ((code-point-list-fix cps)
             (code-point-list-fix (cdr cps))
             (code-point-list-fix (cddr cps))
             (all-extend-p cps ver)
             (all-extend-p (cdr cps) ver)
             (all-extend-p (cddr cps) ver)))

  (defrulel grapheme-clusters-when-emoji-flag-sequence-p
    (implies (emoji-flag-sequence-p cps ver)
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (emoji-flag-sequence-p
             grapheme-clusters
             grapheme-boundary-p
             grapheme-boundary-rule-at
             regional-indicators-before)
    :disable (grapheme-clusters-from-in-terms-of-grapheme-pieces
              grapheme-clusters-when-all-extend-p-after-first)
    :expand ((grapheme-clusters-from nil cps ver)
             (grapheme-clusters-from (list (code-point-fix (car cps)))
                                     (cdr cps)
                                     ver)
             (grapheme-clusters-from (list (code-point-fix (cadr cps))
                                           (code-point-fix (car cps)))
                                     (cddr cps)
                                     ver)
             (regional-indicators-before (list (code-point-fix (car cps)))
                                         ver)))

  (defrulel cdr-of-code-point-list-fix
    (equal (cdr (code-point-list-fix cps))
           (code-point-list-fix (cdr cps)))
    :expand ((code-point-list-fix cps)))

  (defrulel emoji-flag-sequence-p-of-nil
    (not (emoji-flag-sequence-p nil ver))
    :enable emoji-flag-sequence-p)

  (defrule grapheme-clusters-when-emoji-core-sequence-p
    (implies (emoji-core-sequence-p cps ver)
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (emoji-core-sequence-p
             emoji-presentation-sequence-p
             emoji-keycap-sequence-p
             emoji-modifier-sequence-p
             emoji-extend-char-p)
    :disable grapheme-clusters-in-terms-of-grapheme-pieces
    :expand ((all-extend-p (cdr cps) ver)
             (all-extend-p (cddr cps) ver)))

  (defrule grapheme-clusters-when-emoji-tag-sequence-p
    (implies (emoji-tag-sequence-p cps ver)
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (emoji-tag-sequence-p
             emoji-tag-base-p
             emoji-presentation-sequence-p
             emoji-modifier-sequence-p
             emoji-extend-char-p)
    :disable grapheme-clusters-in-terms-of-grapheme-pieces
    :expand ((all-extend-p (cdr cps) ver)))

  ;; Two emoji ZWJ sequences that are two grapheme clusters each,
  ;; in every version.

  (defrule emoji-zwj-sequences-of-two-grapheme-clusters
    (b* ((ver (version-fix ver))
         (flags '(#x1F1FA #x1F1F8 #x200D #x1F1EC #x1F1E7))
         (digits '(#x31 #x200D #x32)))
      (and (emoji-zwj-sequence-p flags ver)
           (equal (grapheme-clusters flags ver)
                  '((#x1F1FA #x1F1F8 #x200D) (#x1F1EC #x1F1E7)))
           (emoji-zwj-sequence-p digits ver)
           (equal (grapheme-clusters digits ver)
                  '((#x31 #x200D) (#x32)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case))
