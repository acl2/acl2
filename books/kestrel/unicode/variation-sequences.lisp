; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "variation-selectors")
(include-book "code-point-types")
(include-book "combining-classes")
(include-book "quick-check")
(include-book "scripts")
(include-book "grapheme-clusters")

(include-book "data/v16.0.0/variation-sequences")
(include-book "data/v17.0.0/variation-sequences")
(include-book "data/v18.0.0/variation-sequences")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ variation-sequences
  :parents (unicode)
  :short "Variation sequences: a character followed by a variation selector
          that asks for a particular form of it."
  :long
  (xdoc::topstring
   (xdoc::p
    "A variation sequence is two code points:
     a variation base followed by a variation selector
     (see @(see variation-selectors)).
     A variation base is a graphic character
     that is not a variation selector,
     whose canonical combining class is 0,
     and whose @('NFD_Quick_Check') and @('NFC_Quick_Check')
     are both `yes'.
     Unicode 18.0.0 states this in its Section 3.6.2,
     as the definitions D57b and D57c;
     Unicode 16.0.0 and 17.0.0 state the same conditions
     in their Section 23.4, Variation Selectors.
     These conditions make normalization leave a variation sequence as it is,
     and make the selector apply to one character.")
   (xdoc::p
    "A variation sequence changes the appearance of its base
     only if it is assigned, that is,
     if it is listed with the appearance that it asks for
     [Unicode, D57d].
     There are three kinds of assigned variation sequences:")
   (xdoc::ul
    (xdoc::li
     "The standardized variation sequences,
      which the file @('StandardizedVariants.txt')
      of the Unicode Character Database lists [Unicode, D57e].")
    (xdoc::li
     "The emoji variation sequences,
      which the file @('emoji/emoji-variation-sequences.txt')
      of the Unicode Character Database lists [Unicode, D57f].
      Each is an emoji character followed by
      U+FE0E VARIATION SELECTOR-15, which asks for
      its text presentation, or by
      U+FE0F VARIATION SELECTOR-16, which asks for
      its emoji presentation [UTS #51, ED-8a and ED-9a].")
    (xdoc::li
     "The ideographic variation sequences,
      which are registered in the Ideographic Variation Database
      [Unicode, D57g].
      That database is not part of
      the Unicode Character Database,
      and this library does not have it."))
   (xdoc::p
    "We take the first two lists, without the descriptions
     of the appearance that each sequence asks for,
     from the Unicode Character Database,
     for each supported version.
     The theorems in @(see variation-sequences-theorems)
     check them against the definitions,
     and show that a variation sequence
     is always one extended grapheme cluster
     (see @(see grapheme-cluster-boundaries))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define variation-base-p ((cp code-point-p) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a code point can be the first code point
          of a variation sequence, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is a variation base [Unicode, D57b]:
     a graphic character [Unicode, D50],
     which is a code point of the basic type graphic
     (see @(see code-point-types)),
     that is not a variation selector,
     whose canonical combining class is 0,
     and whose @('NFD_Quick_Check') and @('NFC_Quick_Check')
     are `yes'.
     The definition D50 leaves it to each implementation
     whether to treat the private use characters as graphic;
     they are not of the basic type graphic, so they are not here."))
  (and (basic-type-case (code-point-basic-type cp ver) :graphic)
       (not (variation-selector-p cp ver))
       (equal (canonical-combining-class cp ver) 0)
       (quick-check-value-case (nfd-quick-check cp ver) :yes)
       (quick-check-value-case (nfc-quick-check cp ver) :yes))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define variation-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is a variation sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a variation base followed by a variation selector
     [Unicode, D57c].
     A variation sequence need not be assigned:
     see @(see variation-sequences)."))
  (and (consp cps)
       (consp (cdr cps))
       (endp (cddr cps))
       (variation-base-p (car cps) ver)
       (variation-selector-p (cadr cps) ver))
  :hooks (:fix)

  ///

  (defrule two-code-points-when-variation-sequence-p
    (implies (variation-sequence-p cps ver)
             (and (consp cps)
                  (consp (cdr cps))
                  (not (consp (cddr cps)))))
    :rule-classes :forward-chaining))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define standardized-variation-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The standardized variation sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file @('StandardizedVariants.txt')
     of the Unicode Character Database lists [Unicode, D57e],
     in the order of the file."))
  (version-case ver
                :v16.0.0 *standardized-variation-sequences-v16.0.0*
                :v17.0.0 *standardized-variation-sequences-v17.0.0*
                :v18.0.0 *standardized-variation-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define standardized-variation-sequence-p ((cps code-point-listp)
                                           (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points
          is a standardized variation sequence,
          in a version of Unicode."
  (and (member-equal (code-point-list-fix cps)
                     (standardized-variation-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define emoji-variation-sequences ((ver versionp))
  :returns (sequences code-point-list-listp)
  :short "The emoji variation sequences, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sequences that the file
     @('emoji/emoji-variation-sequences.txt')
     of the Unicode Character Database lists [Unicode, D57f],
     in the order of the file."))
  (version-case ver
                :v16.0.0 *emoji-variation-sequences-v16.0.0*
                :v17.0.0 *emoji-variation-sequences-v17.0.0*
                :v18.0.0 *emoji-variation-sequences-v18.0.0*)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define emoji-variation-sequence-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a list of code points is an emoji variation sequence,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the valid text presentation sequences
     and the valid emoji presentation sequences
     [UTS #51, ED-8a and ED-9a]."))
  (and (member-equal (code-point-list-fix cps)
                     (emoji-variation-sequences ver))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define mongolian-free-variation-selector-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is one of
          the four Mongolian free variation selectors."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are U+180B MONGOLIAN FREE VARIATION SELECTOR ONE
     to U+180D MONGOLIAN FREE VARIATION SELECTOR THREE,
     and U+180F MONGOLIAN FREE VARIATION SELECTOR FOUR
     [Unicode, D57e]."))
  (b* ((cp (code-point-fix cp)))
    (or (and (<= #x180B cp) (<= cp #x180D))
        (equal cp #x180F)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection variation-sequences-theorems
  :short "The lists of assigned variation sequences
          checked against the definitions,
          and the grapheme clusters of variation sequences."
  :long
  (xdoc::topstring
   (xdoc::p
    "The theorems about the lists are proved by evaluation on the lists,
     for each version; so adding a version checks them for that version.
     They say that:")
   (xdoc::ul
    (xdoc::li
     "Every standardized variation sequence
      and every emoji variation sequence
      is a variation sequence [Unicode, D57c].")
    (xdoc::li
     "A standardized variation sequence
      uses a Mongolian free variation selector
      exactly when its base is in the Mongolian script
      [Unicode, D57e].")
    (xdoc::li
     "An emoji variation sequence is an emoji character
      followed by U+FE0E or U+FE0F [Unicode, D57f]
      [UTS #51, ED-8a and ED-9a],
      and the emoji characters that are followed by U+FE0E
      are those that are followed by U+FE0F:
      each one has both its text presentation sequence
      and its emoji presentation sequence.")
    (xdoc::li
     "No sequence is both a standardized variation sequence
      and an emoji variation sequence."))
   (xdoc::p
    "One more theorem holds for every variation sequence,
     assigned or not:
     a variation sequence is one extended grapheme cluster,
     because the @('Grapheme_Cluster_Break') of every variation selector
     is @('Extend'), and that of every graphic character
     is not @('Control'), @('CR') or @('LF');
     so rule GB9 of [UAX #29, Section 3.1.1]
     keeps the two code points together.
     These two facts are proved by checking every code point,
     for each version."))

  ;; Every assigned variation sequence is a variation sequence.
  ;; (VSeq is the abbreviation of [Unicode, D57c].)

  (local
   (std::deflist vseq-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (variation-sequence-p x ver)))

  (defrulel variation-sequence-p-when-member-equal-of-fix
    (implies (and (member-equal (code-point-list-fix cps) x)
                  (vseq-listp x (version-fix ver)))
             (variation-sequence-p cps ver))
    :use (:instance variation-sequence-p-when-member-equal-of-vseq-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x x)
                    (ver (version-fix ver))))

  (defrulel vseq-listp-of-standardized-variation-sequences
    (vseq-listp (standardized-variation-sequences ver) (version-fix ver))
    :enable (standardized-variation-sequences
             version-fix-in-terms-of-version-case)
    :disable vseq-listp-of-cons)

  (defrulel vseq-listp-of-emoji-variation-sequences
    (vseq-listp (emoji-variation-sequences ver) (version-fix ver))
    :enable (emoji-variation-sequences
             version-fix-in-terms-of-version-case)
    :disable vseq-listp-of-cons)

  (defrule variation-sequence-p-when-standardized-variation-sequence-p
    (implies (standardized-variation-sequence-p cps ver)
             (variation-sequence-p cps ver))
    :rule-classes (:rewrite :forward-chaining)
    :enable standardized-variation-sequence-p)

  (defrule variation-sequence-p-when-emoji-variation-sequence-p
    (implies (emoji-variation-sequence-p cps ver)
             (variation-sequence-p cps ver))
    :rule-classes (:rewrite :forward-chaining)
    :enable emoji-variation-sequence-p)

  ;; The Mongolian free variation selectors and the Mongolian script.

  (local
   (define mongolian-ok ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (or (not (variation-sequence-p cps ver))
         (equal (mongolian-free-variation-selector-p (cadr cps))
                (equal (code-point-script (car cps) ver)
                       (script-mongolian))))
     :guard-hints (("Goal" :in-theory (enable variation-sequence-p)))
     :hooks (:fix)))

  (local
   (std::deflist mongolian-ok-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (mongolian-ok x ver)))

  (defrulel mongolian-ok-listp-of-standardized-variation-sequences
    (mongolian-ok-listp (standardized-variation-sequences ver)
                        (version-fix ver))
    :enable (standardized-variation-sequences
             version-fix-in-terms-of-version-case)
    :disable mongolian-ok-listp-of-cons)

  (defrule mongolian-free-variation-selector-p-when-standardized
    (implies (standardized-variation-sequence-p cps ver)
             (equal (mongolian-free-variation-selector-p (cadr cps))
                    (equal (code-point-script (car cps) ver)
                           (script-mongolian))))
    :enable (standardized-variation-sequence-p mongolian-ok)
    :disable mongolian-ok-when-member-equal-of-mongolian-ok-listp
    :use (:instance mongolian-ok-when-member-equal-of-mongolian-ok-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (standardized-variation-sequences ver))
                    (ver (version-fix ver))))

  ;; The emoji variation sequences: EVS-OK checks the facts above
  ;; on one of them.

  (local
   (define evs-ok ((cps code-point-listp) (ver versionp))
     :returns (yes/no booleanp)
     (and (consp cps)
          (emoji-p (car cps) ver)
          (consp (cdr cps))
          (endp (cddr cps))
          (b* ((selector (cadr cps))
               (other (if (equal selector #xFE0E) #xFE0F #xFE0E)))
            (and (or (equal selector #xFE0E)
                     (equal selector #xFE0F))
                 (member-equal (list (car cps) other)
                               (emoji-variation-sequences ver))
                 (not (member-equal cps
                                    (standardized-variation-sequences
                                     ver))))))
     :hooks nil))

  (local
   (std::deflist evs-ok-listp (x ver)
     :guard (and (code-point-list-listp x)
                 (versionp ver))
     (evs-ok x ver)))

  (defrulel evs-ok-listp-of-emoji-variation-sequences
    (evs-ok-listp (emoji-variation-sequences ver)
                              (version-fix ver))
    :enable (emoji-variation-sequences
             standardized-variation-sequences
             version-fix-in-terms-of-version-case)
    :disable evs-ok-listp-of-cons)

  (defrule emoji-p-when-emoji-variation-sequence-p
    (implies (emoji-variation-sequence-p cps ver)
             (emoji-p (car cps) ver))
    :enable (emoji-variation-sequence-p evs-ok)
    :disable evs-ok-when-member-equal-of-evs-ok-listp
    :use (:instance evs-ok-when-member-equal-of-evs-ok-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (emoji-variation-sequences ver))
                    (ver (version-fix ver))))

  (defrule selector-when-emoji-variation-sequence-p
    (implies (and (emoji-variation-sequence-p cps ver)
                  (code-point-listp cps))
             (or (equal (cadr cps) #xFE0E)
                 (equal (cadr cps) #xFE0F)))
    :rule-classes nil
    :enable (emoji-variation-sequence-p evs-ok)
    :disable evs-ok-when-member-equal-of-evs-ok-listp
    :use (:instance evs-ok-when-member-equal-of-evs-ok-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (emoji-variation-sequences ver))
                    (ver (version-fix ver))))

  (defrule emoji-variation-sequence-p-of-text-and-emoji-selectors
    (equal (emoji-variation-sequence-p (list cp #xFE0E) ver)
           (emoji-variation-sequence-p (list cp #xFE0F) ver))
    :enable (emoji-variation-sequence-p evs-ok)
    :disable evs-ok-when-member-equal-of-evs-ok-listp
    :use ((:instance evs-ok-when-member-equal-of-evs-ok-listp
                     (acl2::a (list (code-point-fix cp) #xFE0E))
                     (acl2::x (emoji-variation-sequences ver))
                     (ver (version-fix ver)))
          (:instance evs-ok-when-member-equal-of-evs-ok-listp
                     (acl2::a (list (code-point-fix cp) #xFE0F))
                     (acl2::x (emoji-variation-sequences ver))
                     (ver (version-fix ver)))))

  (defrule not-standardized-variation-sequence-p-when-emoji
    (implies (emoji-variation-sequence-p cps ver)
             (not (standardized-variation-sequence-p cps ver)))
    :enable (emoji-variation-sequence-p
             standardized-variation-sequence-p
             evs-ok)
    :disable evs-ok-when-member-equal-of-evs-ok-listp
    :use (:instance evs-ok-when-member-equal-of-evs-ok-listp
                    (acl2::a (code-point-list-fix cps))
                    (acl2::x (emoji-variation-sequences ver))
                    (ver (version-fix ver))))

  ;; A variation sequence is one grapheme cluster.
  ;; The two facts about Grapheme_Cluster_Break are checked on every code
  ;; point, for each version.

  (local
   (define cluster-ok ((cp code-point-p) (ver versionp))
     :returns (yes/no booleanp)
     (b* ((kind (grapheme-cluster-break-kind
                 (code-point-grapheme-cluster-break cp ver))))
       (and (or (not (variation-selector-p cp ver))
                (eq kind :extend))
            (or (not (basic-type-case (code-point-basic-type cp ver)
                                      :graphic))
                (not (member-eq kind '(:control :cr :lf))))))
     :hooks nil))

  (local
   (std::deflist cluster-ok-listp (x ver)
     :guard (and (code-point-listp x)
                 (versionp ver))
     (cluster-ok x ver)))

  (local (comp t)) ; GCL needs compiled recursion for the full code-point list.

  (defrulel cluster-ok-listp-of-all-code-points
    (cluster-ok-listp (all-code-points) (version-fix ver))
    :enable (version-fix-in-terms-of-version-case
             (:e all-code-points))
    :disable cluster-ok-listp-of-cons)

  (defrule grapheme-cluster-break-kind-when-variation-selector-p
    (implies (variation-selector-p cp ver)
             (equal (grapheme-cluster-break-kind
                     (code-point-grapheme-cluster-break cp ver))
                    :extend))
    :enable cluster-ok
    :use (:instance cluster-ok-when-member-equal-of-cluster-ok-listp
                    (acl2::a (code-point-fix cp))
                    (acl2::x (all-code-points))
                    (ver (version-fix ver))))

  (defrule grapheme-cluster-break-kind-when-graphic
    (implies (basic-type-case (code-point-basic-type cp ver) :graphic)
             (b* ((kind (grapheme-cluster-break-kind
                         (code-point-grapheme-cluster-break cp ver))))
               (and (not (equal kind :control))
                    (not (equal kind :cr))
                    (not (equal kind :lf)))))
    :enable cluster-ok
    :use (:instance cluster-ok-when-member-equal-of-cluster-ok-listp
                    (acl2::a (code-point-fix cp))
                    (acl2::x (all-code-points))
                    (ver (version-fix ver))))

  (defrule grapheme-clusters-when-variation-sequence-p
    (implies (variation-sequence-p cps ver)
             (equal (grapheme-clusters cps ver)
                    (list (code-point-list-fix cps))))
    :enable (variation-sequence-p
             variation-base-p
             grapheme-clusters
             grapheme-clusters-from
             grapheme-boundary-p
             grapheme-boundary-rule-at)
    :disable grapheme-clusters-from-in-terms-of-grapheme-pieces
    :expand ((grapheme-clusters-from nil cps ver)
             (grapheme-clusters-from (list (code-point-fix (car cps)))
                                     (cdr cps)
                                     ver)
             (grapheme-clusters-from (list (code-point-fix (cadr cps))
                                           (code-point-fix (car cps)))
                                     (cddr cps)
                                     ver))))
