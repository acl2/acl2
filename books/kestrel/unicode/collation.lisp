; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "ducet")
(include-book "normalization")
(include-book "general-category")
(include-book "ideographic")
(include-book "blocks")

(include-book "kestrel/fty/nat-list-list" :dir :system)
(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))
(local (include-book "kestrel/arithmetic-light/ash" :dir :system))
(local (include-book "kestrel/bv/logand" :dir :system))
(local (include-book "kestrel/bv/logior" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ collation
  :parents (unicode)
  :short "The Unicode Collation Algorithm [UTS #10]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The Unicode Collation Algorithm orders strings,
     with the Default Unicode Collation Element Table (DUCET)
     of [UTS #10] (see @(see ducet)).
     It compares two strings in four steps [UTS #10, Section 7]:")
   (xdoc::ol
    (xdoc::li
     "Each string is put in Normalization Form D (NFD)
      [UTS #10, Section 7.1] (see @(tsee nfd)).")
    (xdoc::li
     "Each string in NFD is mapped to an array of collation elements
      [UTS #10, Section 7.2] (see @(tsee collation-element-array)),
      whose variable collation elements are then handled
      as an option says [UTS #10, Section 4]
      (see @(tsee collation-element-weights)).")
    (xdoc::li
     "A sort key is formed from the weights of each level in turn
      [UTS #10, Section 7.3] (see @(tsee collation-sort-key)).")
    (xdoc::li
     "The two sort keys are compared [UTS #10, Section 7.4]
      (see @(tsee sort-key-compare) and @(tsee collation-compare))."))
   (xdoc::p
    "The options of a comparison are in @(tsee collation-options):
     the handling of the variable collation elements,
     the levels that the sort keys have, up to the identical level,
     and whether the secondary weights are compared backward.")
   (xdoc::p
    "Code points that have no mapping in the DUCET,
     such as the unified ideographs, the unassigned code points
     and the surrogates,
     get implicit weights [UTS #10, Section 10.1]
     (see @(tsee implicit-collation-elements)).")
   (xdoc::p
    "The conformance test of [UTS #10, Section 12.2] is run
     on every line of its files, for each supported version:
     see @(see collation-test-file).
     Tailoring [UTS #10, Section 8], which includes
     the root collation of the Common Locale Data Repository,
     and searching and matching [UTS #10, Section 11] are not modeled;
     neither is the option Shift-Trimmed,
     which UCA 18.0 removed from [UTS #10, Section 4]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum collation-variable-weighting
  :short "Fixtype of the options for the variable collation elements
          [UTS #10, Section 4]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The variable collation elements are those of
     whitespace, punctuation and most symbols.
     With @(':non-ignorable'), they are like the others.
     With @(':blanked'), they and the ignorable collation elements
     that follow them have all their weights set to zero.
     With @(':shifted'), their weights are set to zero
     at levels 1 to 3 and their primary weight moves to a fourth level,
     and the ignorable collation elements that follow them
     have all their weights set to zero:
     see @(tsee collation-element-weights).
     The conformance test has files for @(':non-ignorable')
     and for @(':shifted')."))
  (:non-ignorable ())
  (:blanked ())
  (:shifted ())
  :pred collation-variable-weighting-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum collation-strength
  :short "Fixtype of the strengths of a comparison:
          the levels that its sort keys have."
  :long
  (xdoc::topstring
   (xdoc::p
    "A strength is a maximum level [UTS #10, Section 7.3]:
     @(':primary') for level 1 only, up to @(':quaternary') for levels 1 to 4.
     The collation elements have three levels,
     and a fourth one with the option @(':shifted')
     (see @(tsee collation-variable-weighting));
     so with another option, @(':quaternary') is the same as @(':tertiary').
     @(':identical') adds the identical level after the others
     [UTS #10, Section 7.3, S3.10]:
     see @(tsee collation-identical-weights).
     The conformance test uses @(':identical')
     [UTS #10, Section 12.2]."))
  (:primary ())
  (:secondary ())
  (:tertiary ())
  (:quaternary ())
  (:identical ())
  :pred collation-strength-p)

;;;;;;;;;;;;;;;;;;;;

(define collation-strength-levels ((strength collation-strength-p))
  :returns (levels posp :rule-classes :type-prescription)
  :short "The highest level of the weights of the collation elements
          that a strength takes, from 1 to 4."
  (collation-strength-case strength
                           :primary 1
                           :secondary 2
                           :tertiary 3
                           :quaternary 4
                           :identical 4)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(fty::defprod collation-options
  :short "Fixtype of the options of a comparison."
  :long
  (xdoc::topstring
   (xdoc::p
    "The options are
     the handling of the variable collation elements
     (see @(tsee collation-variable-weighting)),
     the strength (see @(tsee collation-strength)),
     and whether the weights of level 2 are compared backward,
     as some French dictionaries order accents
     [UTS #10, Section 3.8.1]:
     see @(tsee collation-backward-level-weights)."))
  ((variable-weighting collation-variable-weighting)
   (strength collation-strength)
   (backward-secondary bool))
  :pred collation-options-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define implicit-weights-range-for ((cp code-point-p)
                                    (ranges implicit-weights-range-listp))
  :returns (range? implicit-weights-range-option-p)
  :parents (implicit-collation-elements)
  :short "The first line @('@implicitweights') of a list
          whose range has a code point."
  (b* (((when (endp ranges)) nil)
       ((implicit-weights-range range) (car ranges))
       ((when (and (<= range.first (code-point-fix cp))
                   (<= (code-point-fix cp) range.last)))
        (implicit-weights-range-fix (car ranges))))
    (implicit-weights-range-for cp (cdr ranges)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define implicit-weights-base ((lead natp)
                               (ranges implicit-weights-range-listp))
  :returns (base? (or (null base?) (natp base?))
                  :rule-classes :type-prescription)
  :parents (implicit-collation-elements)
  :short "The smallest first code point of the lines @('@implicitweights')
          of a list that have a lead weight."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @('nil') if there is no such line."))
  (b* (((when (endp ranges)) nil)
       ((implicit-weights-range range) (car ranges))
       (rest (implicit-weights-base lead (cdr ranges)))
       ((unless (equal range.lead (nfix lead))) rest))
    (if rest (min range.first rest) range.first))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define implicit-collation-elements ((cp code-point-p) (ver versionp))
  :returns (elements collation-element-listp)
  :short "The collation elements of a code point
          that has no mapping in the DUCET [UTS #10, Section 10.1.3],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Such a code point gets the two collation elements
     @('[.AAAA.0020.0002][.BBBB.0000.0000]'),
     where the primary weights @('AAAA') and @('BBBB')
     are computed from the code point
     as [UTS #10, Table 16] says:")
   (xdoc::ul
    (xdoc::li
     "If the code point is assigned (see @(tsee assigned-p))
      and in the range of a line @('@implicitweights') of the DUCET,
      @('AAAA') is the lead weight of the line,
      and @('BBBB') is the bit 15 put on the difference
      between the code point and the smallest first code point
      of the lines with that lead weight.
      These are the siniform ideographic scripts:
      Tangut, Nushu and Khitan Small Script,
      with Jurchen and Seal from 18.0.0 on.
      The lines do not say which first code point to subtract;
      [UTS #10, Table 16] gives it,
      and it is the smallest one of the lines with the same lead weight:
      for example, @('17000') for both lines of Tangut in 16.0.0,
      whose ranges start at @('17000') and @('18D00').")
    (xdoc::li
     "Otherwise, @('AAAA') is the sum of a base and of the code point
      shifted right by 15 bits,
      and @('BBBB') is the bit 15 put on the 15 low bits of the code point.
      The base is @('FB40') for a unified ideograph
      (see @(tsee unified-ideograph-p))
      of the blocks CJK Unified Ideographs
      and CJK Compatibility Ideographs,
      @('FB80') for another unified ideograph,
      and @('FBC0') for any other code point,
      such as an unassigned code point or a surrogate."))
   (xdoc::p
    "The second collation element has zero secondary and tertiary weights:
     [UTS #10, Section 9.2] allows that,
     and the two primary weights are as one weight
     (see @(tsee collation-elements-wf1-p)).
     A surrogate, which [UTS #10, Section 10.1.1] allows
     to be weighted as an unassigned code point,
     is weighted so here,
     as the conformance test expects."))
  (b* ((cp (code-point-fix cp))
       (ranges (ducet-implicit-weights ver))
       (range (implicit-weights-range-for cp ranges))
       ((mv aaaa bbbb)
        (if (and range (assigned-p cp ver))
            (b* ((lead (implicit-weights-range->lead range))
                 (base (or (implicit-weights-base lead ranges) cp)))
              (mv lead (logior (nfix (- cp base)) #x8000)))
          (mv (+ (cond ((not (unified-ideograph-p cp ver)) #xFBC0)
                       ((member-equal (code-point-block cp ver)
                                      '("CJK Unified Ideographs"
                                        "CJK Compatibility Ideographs"))
                        #xFB40)
                       (t #xFB80))
                 (ash cp -15))
              (logior (logand cp #x7FFF) #x8000)))))
    (list (collation-element nil aaaa #x20 2)
          (collation-element nil bbbb 0 0)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define collation-unblocked-p ((cp code-point-p)
                               (between code-point-listp)
                               (ver versionp))
  :returns (yes/no booleanp)
  :parents (collation-element-array)
  :short "Check if a non-starter is unblocked
          with respect to the code points before some code points
          [UTS #10, UTS10-D35], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "A code point @('B') between them blocks the non-starter @('C')
     if its @('Canonical_Combining_Class') is 0
     or is at least that of @('C') [UTS #10, UTS10-D34]."))
  (or (endp between)
      (b* ((class (canonical-combining-class (car between) ver)))
        (and (not (equal class 0))
             (< class (canonical-combining-class cp ver))
             (collation-unblocked-p cp (cdr between) ver))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-longest-match ((first code-point-p)
                                 (after code-point-listp)
                                 (n natp)
                                 (table collation-element-tablep))
  :guard (<= n (len after))
  :returns (length natp :rule-classes :type-prescription)
  :parents (collation-element-array)
  :short "The number of the code points after a code point
          that the longest mapping of a table that starts at it takes,
          up to some number [UTS #10, Section 7.2, S2.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is the largest @($k$), at most @($n$),
     such that the code point and the first @($k$) code points after it
     are the code points of a mapping of the table,
     or 0 if there is none.
     The mapping need not have a prefix in the table:
     [UTS #10, Section 7.2] says that a contraction of three code points
     must be found even without a contraction of the first two."))
  (b* (((when (zp n)) 0)
       ((mv in? &)
        (collation-element-table-lookup (cons (code-point-fix first)
                                              (take n after))
                                        table))
       ((when in?) (lnfix n)))
    (collation-longest-match first after (1- n) table))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil
  ///
  (defret collation-longest-match-upper-bound
    (<= length (nfix n))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define collation-discontiguous-match ((key code-point-listp)
                                       (skipped code-point-listp)
                                       (rest code-point-listp)
                                       (table collation-element-tablep)
                                       (ver versionp))
  :returns (mv (new-key code-point-listp)
               (new-rest code-point-listp))
  :parents (collation-element-array)
  :short "Extend a match by the non-starters that follow it
          [UTS #10, Section 7.2, S2.1.1 to S2.1.3],
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The key is the code points of the match so far,
     the skipped code points are the non-starters after it
     that were not added to it,
     and the rest is the code points after those.
     Each non-starter @('C') at the start of the rest
     is added to the key if it is unblocked with respect to the key
     (see @(tsee collation-unblocked-p))
     and the key with @('C') is a mapping of the table;
     otherwise it is skipped.
     This stops at the first starter.
     The results are the key
     and the code points after the match,
     which are the skipped non-starters followed by the rest."))
  (b* ((key (code-point-list-fix key))
       (skipped (code-point-list-fix skipped))
       ((when (endp rest)) (mv key skipped))
       (c (code-point-fix (car rest)))
       ((when (starter-p c ver))
        (mv key (append skipped (code-point-list-fix rest))))
       (longer (append key (list c)))
       ((mv in? &) (collation-element-table-lookup longer table))
       ((when (and in? (collation-unblocked-p c skipped ver)))
        (collation-discontiguous-match longer skipped (cdr rest) table ver)))
    (collation-discontiguous-match key
                                   (append skipped (list c))
                                   (cdr rest)
                                   table
                                   ver))
  :measure (len rest)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  ///
  (defret len-of-collation-discontiguous-match.new-rest
    (<= (len new-rest)
        (+ (len skipped) (len rest)))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable len fix)))))

;;;;;;;;;;;;;;;;;;;;

(defrulel len-of-nthcdr-upper-bound
  (<= (len (nthcdr n x)) (len x))
  :rule-classes :linear
  :enable (nfix fix))

(define collation-length-up-to ((cps code-point-listp) (n natp))
  :returns (length natp :rule-classes :type-prescription)
  :parents (collation-element-array)
  :short "The length of a list of code points,
          or a number if the list is longer than the number."
  :long
  (xdoc::topstring
   (xdoc::p
    "This function does not go through the whole list.
     It is executed in @(tsee collation-element-array-from),
     for the number of code points after a code point
     that a mapping of the table can take.
     This function is this library's own."))
  (if (or (zp n)
          (endp cps))
      0
    (+ 1 (collation-length-up-to (cdr cps) (1- n))))
  :hooks nil ; done below

  ///

  (defruled collation-length-up-to-is-min-of-len
    (equal (collation-length-up-to cps n)
           (min (nfix n) (len cps)))
    :induct t
    :enable (min nfix fix zp len))

  (fty::deffixequiv collation-length-up-to
    :hints
    (("Goal" :in-theory (enable collation-length-up-to-is-min-of-len)))))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-array-from ((cps code-point-listp)
                                      (table collation-element-tablep)
                                      (max-length natp)
                                      (ver versionp))
  :returns (elements collation-element-listp)
  :parents (collation-element-array)
  :short "The collation elements of a list of code points in NFD,
          with a table of mappings of at most some number of code points,
          in a version of Unicode [UTS #10, Section 7.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The match at the first code point is the longest mapping
     that starts there (see @(tsee collation-longest-match)),
     extended by the non-starters that follow it
     (see @(tsee collation-discontiguous-match)).
     Its collation elements are those of the mapping,
     or the implicit ones of the first code point
     if no mapping starts there
     (see @(tsee implicit-collation-elements)).
     Then the code points after the match are processed in the same way."))
  (b* (((when (endp cps)) nil)
       (first (code-point-fix (car cps)))
       (after (code-point-list-fix (cdr cps)))
       (k (collation-longest-match
           first
           after
           (mbe :logic (min (nfix (1- (nfix max-length)))
                            (len after))
                :exec (collation-length-up-to after
                                              (nfix (1- (nfix max-length)))))
           table))
       ((mv key rest) (collation-discontiguous-match (cons first
                                                           (take k after))
                                                     nil
                                                     (nthcdr k after)
                                                     table
                                                     ver))
       ((mv in? elements) (collation-element-table-lookup key table))
       (elements (if in?
                     (collation-element-list-fix elements)
                   (implicit-collation-elements first ver))))
    (append elements
            (collation-element-array-from rest table max-length ver)))
  :measure (len cps)
  :hints (("Goal" :in-theory (e/d (len o-p o-finp o<)
                                  (acl2::len-of-nthcdr))))
  :guard-hints (("Goal"
                 :in-theory (enable min
                                    nfix
                                    fix
                                    collation-length-up-to-is-min-of-len)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-array ((cps code-point-listp) (ver versionp))
  :returns (elements collation-element-listp)
  :short "The collation elements of a list of code points in NFD,
          with the DUCET of a version of Unicode
          [UTS #10, Section 7.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points are expected to be in NFD,
     which the first step of the algorithm makes them
     (see @(tsee collation-sort-key))."))
  (b* ((ver (version-fix ver)))
    (collation-element-array-from (code-point-list-fix cps)
                                  (ducet-table ver)
                                  (ducet-max-length ver)
                                  ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define collation-element-weights-from
  ((elements collation-element-listp)
   (option collation-variable-weighting-p)
   (after-variable booleanp))
  :returns (weights acl2::nat-list-listp)
  :parents (collation-element-weights)
  :short "The weights of a list of collation elements,
          with an option for the variable collation elements,
          after a variable collation element or not."
  (b* (((when (endp elements)) nil)
       ((collation-element element) (car elements))
       (ignorable (zp element.primary))
       (completely-ignorable (and ignorable
                                  (zp element.secondary)
                                  (zp element.tertiary)))
       ((mv weights after-variable)
        (collation-variable-weighting-case
         option
         :non-ignorable
         (mv (list element.primary element.secondary element.tertiary)
             nil)
         :blanked
         (cond (element.variable (mv (list 0 0 0) t))
               ((and ignorable after-variable) (mv (list 0 0 0) t))
               (t (mv (list element.primary
                            element.secondary
                            element.tertiary)
                      nil)))
         :shifted
         (cond (completely-ignorable (mv (list 0 0 0 0) after-variable))
               (element.variable (mv (list 0 0 0 element.primary) t))
               (ignorable (if after-variable
                              (mv (list 0 0 0 0) t)
                            (mv (list 0
                                      element.secondary
                                      element.tertiary
                                      #xFFFF)
                                nil)))
               (t (mv (list element.primary
                            element.secondary
                            element.tertiary
                            #xFFFF)
                      nil))))))
    (cons weights
          (collation-element-weights-from (cdr elements)
                                          option
                                          after-variable)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-element-weights ((elements collation-element-listp)
                                   (option collation-variable-weighting-p))
  :returns (weights acl2::nat-list-listp)
  :short "The weights of a list of collation elements,
          with an option for the variable collation elements
          [UTS #10, Section 4]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has, for each collation element,
     the list of its weights from level 1 up:
     three weights, or four with the option @(':shifted').")
   (xdoc::ul
    (xdoc::li
     "With @(':non-ignorable'),
      the weights are those of the collation element.")
    (xdoc::li
     "With @(':blanked'),
      the weights of a variable collation element are zero,
      and so are those of the ignorable collation elements that follow it,
      up to the next collation element whose primary weight is not zero.")
    (xdoc::li
     "With @(':shifted'), as [UTS #10, Table 11] says,
      a completely ignorable collation element has four zero weights,
      a variable collation element has zero weights at levels 1 to 3
      and its primary weight at level 4,
      an ignorable collation element has four zero weights
      after a variable collation element
      and the weight @('FFFF') at level 4 otherwise,
      and another collation element has the weight @('FFFF') at level 4.
      An ignorable collation element is after a variable one
      if no collation element whose primary weight is not zero
      comes between them:
      [UTS #10, Section 4] sets to zero
      any sequence of ignorable collation elements
      that follows a variable one,
      and the completely ignorable collation elements
      are ignorable collation elements [UTS #10, UTS10-D14]."))
   (xdoc::p
    "The weight @('FFFF') is above the primary weights
     of the variable collation elements,
     which [UTS #10, Section 4] asks of it."))
  (collation-element-weights-from (collation-element-list-fix elements)
                                  (collation-variable-weighting-fix option)
                                  nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define collation-level-weights ((weights acl2::nat-list-listp)
                                 (level posp))
  :returns (level-weights nat-listp)
  :parents (collation-sort-key)
  :short "The weights of a level other than zero, in order
          [UTS #10, Section 7.3, S3.4 and S3.5]."
  (b* (((when (endp weights)) nil)
       (weight (nfix (nth (1- (acl2::pos-fix level)) (car weights))))
       (rest (collation-level-weights (cdr weights) level)))
    (if (zp weight) rest (cons weight rest)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-backward-level-weights-from
  ((weights acl2::nat-list-listp)
   (level posp)
   (segments booleanp)
   (segment nat-listp))
  :returns (level-weights nat-listp
                          :hints (("Goal" :induct t
                                   :in-theory (enable nfix))))
  :parents (collation-backward-level-weights)
  :short "The weights of a level other than zero, backward,
          after some weights of a segment."
  :long
  (xdoc::topstring
   (xdoc::p
    "The weights of the segment so far
     are in reverse order already."))
  (b* (((when (endp weights)) (nat-list-fix segment))
       (weight (nfix (nth (1- (acl2::pos-fix level)) (car weights))))
       ((when (and segments
                   (equal (nfix (car (car weights))) #x200)))
        (append (nat-list-fix segment)
                (if (zp weight) nil (list weight))
                (collation-backward-level-weights-from (cdr weights)
                                                       level
                                                       segments
                                                       nil))))
    (if (zp weight)
        (collation-backward-level-weights-from (cdr weights)
                                               level
                                               segments
                                               segment)
      (collation-backward-level-weights-from (cdr weights)
                                             level
                                             segments
                                             (cons weight
                                                   (nat-list-fix segment)))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-backward-level-weights ((weights acl2::nat-list-listp)
                                          (level posp)
                                          (ver versionp))
  :returns (level-weights nat-listp)
  :parents (collation-sort-key)
  :short "The weights of a level other than zero, backward
          [UTS #10, Section 7.3, S3.6 to S3.9], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Up to UCA 17.0, the weights are in reverse order.
     From UCA 18.0 on, the collation elements are split into segments
     at the collation elements of U+FFFE,
     whose primary weight is @('0200');
     the segments are taken in order,
     the weights of each segment are in reverse order,
     and the weight of the level of each collation element of U+FFFE
     goes between the segments that it separates
     [UTS #10, Sections 7.3 and 10.1.5].
     In the DUCET of 18.0.0, U+FFFE is the only code point
     with a collation element whose primary weight is @('0200')."))
  (collation-backward-level-weights-from weights
                                         level
                                         (version<= (version-v18.0.0) ver)
                                         nil)
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-sort-key-levels ((weights acl2::nat-list-listp)
                                   (level posp)
                                   (levels natp)
                                   (backward-secondary booleanp)
                                   (ver versionp))
  :returns (key nat-listp)
  :parents (collation-sort-key)
  :short "The part of a sort key of the levels
          from a level up to a maximum level
          [UTS #10, Section 7.3, S3.1 to S3.9]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each level after the first one starts with the level separator 0
     [UTS #10, UTS10-D37].
     The weights of level 2 are backward
     if the option of the backward secondary weights is set."))
  (b* ((level (acl2::pos-fix level))
       ((when (< (nfix levels) level)) nil)
       (level-weights (if (and backward-secondary (equal level 2))
                          (collation-backward-level-weights weights 2 ver)
                        (collation-level-weights weights level))))
    (append (if (equal level 1) nil (list 0))
            level-weights
            (collation-sort-key-levels weights
                                       (1+ level)
                                       levels
                                       backward-secondary
                                       ver)))
  :measure (nfix (- (1+ (nfix levels)) (acl2::pos-fix level)))
  :hints (("Goal" :in-theory (enable nfix fix acl2::pos-fix o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-identical-weights ((cps code-point-listp) (ver versionp))
  :returns (weights nat-listp)
  :parents (collation-sort-key)
  :short "The weights of the identical level of a list of code points in NFD
          [UTS #10, Section 7.3, S3.10], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The identical level is the code points of the NFD form of the string,
     after the weights of the other levels.
     From UCA 18.0 on, U+FFFE has a unique weight there,
     below those of the other code points
     [UTS #10, Sections 7.3 and 10.1.5].
     So here the weight of each code point is the code point plus two,
     and U+FFFE has the weight 1 from 18.0.0 on;
     the level separator before them is 0, below them all.
     [UTS #10, Section 7.3, S3.10] does not say
     to append a level separator before the identical level,
     but the conformance test needs one
     (see @(see collation-test-file))."))
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (weight (if (and (equal cp #xFFFE)
                        (version<= (version-v18.0.0) ver))
                   1
                 (+ cp 2))))
    (cons weight (collation-identical-weights (cdr cps) ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define collation-sort-key ((cps code-point-listp)
                            (ver versionp)
                            (options collation-options-p))
  :returns (key nat-listp)
  :short "The sort key of a list of code points,
          with options, in a version of Unicode
          [UTS #10, Sections 7.1 to 7.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points are put in NFD,
     their collation elements are found with the DUCET,
     the variable collation elements are handled as the option says,
     and the weights of the levels up to the one of the strength
     are appended, each level after the first one
     after the level separator 0.
     With the strength @(':identical'),
     the level separator and the weights of the identical level follow.")
   (xdoc::p
    "Two sort keys are compared by @(tsee sort-key-compare)."))
  (b* ((ver (version-fix ver))
       ((collation-options options) options)
       (nfd (nfd cps ver))
       (weights (collation-element-weights
                 (collation-element-array nfd ver)
                 options.variable-weighting))
       (levels (min (if (collation-variable-weighting-case
                         options.variable-weighting
                         :shifted)
                        4
                      3)
                    (collation-strength-levels options.strength)))
       (key (collation-sort-key-levels weights
                                       1
                                       levels
                                       options.backward-secondary
                                       ver)))
    (if (collation-strength-case options.strength :identical)
        (append key (list 0) (collation-identical-weights nfd ver))
      key))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define sort-key-compare ((key1 nat-listp) (key2 nat-listp))
  :returns (order (member-eq order '(:less :equal :greater)))
  :short "Compare two sort keys [UTS #10, Section 7.4]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result is @(':less'), @(':equal') or @(':greater').
     The keys are compared weight by weight, from the first one;
     a key that is the start of a longer key is less than it."))
  (b* (((when (endp key1)) (if (endp key2) :equal :less))
       ((when (endp key2)) :greater)
       (weight1 (nfix (car key1)))
       (weight2 (nfix (car key2)))
       ((when (< weight1 weight2)) :less)
       ((when (< weight2 weight1)) :greater))
    (sort-key-compare (cdr key1) (cdr key2)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define collation-compare ((cps1 code-point-listp)
                           (cps2 code-point-listp)
                           (ver versionp)
                           (options collation-options-p))
  :returns (order (member-eq order '(:less :equal :greater)))
  :short "Compare two lists of code points
          with the Unicode Collation Algorithm and the DUCET,
          with options, in a version of Unicode [UTS #10, Section 7]."
  (sort-key-compare (collation-sort-key cps1 ver options)
                    (collation-sort-key cps2 ver options))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ collation-theorems
  :short "Theorems about the Unicode Collation Algorithm."
  :long
  (xdoc::topstring
   (xdoc::p
    "The comparison of sort keys is a total order:
     a key compares as equal to itself,
     the comparison of two keys in the other order gives the opposite result
     (the rule @('sort-key-compare-when-swapped') is disabled:
     it applies to the comparison in its own right side,
     so it would loop),
     the comparison is transitive,
     and two keys compare as equal exactly when they are the same list.")
   (xdoc::p
    "A sort key depends only on the NFD form of the string,
     so canonical equivalents (see @(tsee canonical-equivalent-p))
     have the same sort key and compare as equal,
     which [UTS #10, UTS10-C1] requires of a conformant implementation.
     With the strength @(':identical'), the converse holds:
     two strings compare as equal exactly when they are canonical equivalents.
     That is what the identical level is for
     [UTS #10, Section 7.3, S3.10].")
   (xdoc::p
    "The DUCET is also consistent with canonical equivalence:
     for each mapping whose code points are not in NFD,
     the collation elements of the NFD of its code points
     are those of the mapping
     (see @(tsee collation-element-mappings-consistent-with-nfd-p)).
     The algorithm never uses these mappings,
     and [UTS #10, Section 9.3.2] says that they can be left out."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(defrule sort-key-compare-of-same
  (equal (sort-key-compare key key) :equal)
  :induct t
  :enable sort-key-compare)

(defruled sort-key-compare-when-swapped
  (equal (sort-key-compare key2 key1)
         (case (sort-key-compare key1 key2)
           (:less :greater)
           (:greater :less)
           (t :equal)))
  :induct (sort-key-compare key1 key2)
  :enable (sort-key-compare nfix))

(defrule sort-key-compare-is-equal
  (equal (equal (sort-key-compare key1 key2) :equal)
         (equal (nat-list-fix key1) (nat-list-fix key2)))
  :induct (sort-key-compare key1 key2)
  :enable (sort-key-compare nfix nat-list-fix))

(local
 (defun sort-key-compare-3-induct (key1 key2 key3)
   (if (or (endp key1) (endp key2) (endp key3))
       (list key1 key2 key3)
     (sort-key-compare-3-induct (cdr key1) (cdr key2) (cdr key3)))))

(defrule sort-key-compare-transitive
  (implies (and (not (equal (sort-key-compare key1 key2) :greater))
                (not (equal (sort-key-compare key2 key3) :greater)))
           (not (equal (sort-key-compare key1 key3) :greater)))
  :induct (sort-key-compare-3-induct key1 key2 key3)
  :enable (sort-key-compare nfix))

;;;;;;;;;;;;;;;;;;;;

(defrule collation-sort-key-of-nfd
  (equal (collation-sort-key (nfd cps ver) ver options)
         (collation-sort-key cps ver options))
  :enable collation-sort-key)

(defrule collation-compare-when-canonical-equivalent-p
  (implies (canonical-equivalent-p cps1 cps2 ver)
           (equal (collation-compare cps1 cps2 ver options)
                  :equal))
  :enable (collation-compare collation-sort-key canonical-equivalent-p))

;;;;;;;;;;;;;;;;;;;;

(local
 (defun after-last-zero (x)
   (cond ((atom x) x)
         ((member-equal 0 (cdr x)) (after-last-zero (cdr x)))
         ((equal (car x) 0) (cdr x))
         (t x))))

(defrulel after-last-zero-of-append
  (implies (not (member-equal 0 b))
           (equal (after-last-zero (append a (cons 0 b)))
                  b))
  :induct (len a)
  :enable (after-last-zero append len member-equal))

(defrulel not-member-0-of-collation-identical-weights
  (not (member-equal 0 (collation-identical-weights cps ver)))
  :induct t
  :enable (collation-identical-weights member-equal))

(local
 (defun cdr-cdr-induct (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (cdr-cdr-induct (cdr x) (cdr y)))))

(defrulel collation-identical-weights-under-iff
  (iff (collation-identical-weights cps ver)
       (consp cps))
  :expand ((collation-identical-weights cps ver)))

(defrulel collation-identical-weights-injective
  (implies (and (code-point-listp cps1)
                (code-point-listp cps2))
           (equal (equal (collation-identical-weights cps1 ver)
                         (collation-identical-weights cps2 ver))
                  (equal cps1 cps2)))
  :induct (cdr-cdr-induct cps1 cps2)
  :enable (collation-identical-weights code-point-p))

(defrulel after-last-zero-of-collation-sort-key
  (implies (collation-strength-case (collation-options->strength options)
                                    :identical)
           (equal (after-last-zero (collation-sort-key cps ver options))
                  (collation-identical-weights (nfd cps ver)
                                               (version-fix ver))))
  :enable collation-sort-key)

(defrulel nfd-equal-when-collation-sort-key-equal
  (implies (and (collation-strength-case (collation-options->strength options)
                                         :identical)
                (equal (collation-sort-key cps1 ver options)
                       (collation-sort-key cps2 ver options)))
           (equal (nfd cps1 ver) (nfd cps2 ver)))
  :rule-classes nil
  :use ((:instance after-last-zero-of-collation-sort-key (cps cps1))
        (:instance after-last-zero-of-collation-sort-key (cps cps2)))
  :disable after-last-zero-of-collation-sort-key)

(defrulel collation-sort-key-equal-when-nfd-equal
  (implies (equal (nfd cps1 ver) (nfd cps2 ver))
           (equal (collation-sort-key cps1 ver options)
                  (collation-sort-key cps2 ver options)))
  :rule-classes nil
  :enable collation-sort-key)

(defrulel equal-of-collation-sort-key-with-identical-strength
  (implies (collation-strength-case (collation-options->strength options)
                                    :identical)
           (equal (equal (collation-sort-key cps1 ver options)
                         (collation-sort-key cps2 ver options))
                  (equal (nfd cps1 ver) (nfd cps2 ver))))
  :use (nfd-equal-when-collation-sort-key-equal
        collation-sort-key-equal-when-nfd-equal))

(defrule collation-compare-with-identical-strength
  (implies (collation-strength-case (collation-options->strength options)
                                    :identical)
           (equal (equal (collation-compare cps1 cps2 ver options) :equal)
                  (canonical-equivalent-p cps1 cps2 ver)))
  :enable (collation-compare canonical-equivalent-p))

;;;;;;;;;;;;;;;;;;;;

(define collation-element-mappings-consistent-with-nfd-p
  ((mappings collation-element-mapping-listp)
   (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the collation elements of each mapping of a list
          whose code points are not in NFD
          are the collation elements of the NFD of its code points,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The algorithm puts a string in NFD before it looks up the DUCET,
     so the mappings whose code points are not in NFD are never used:
     [UTS #10, Section 9.3.2] says that they can be left out
     with no change to the order.
     They agree with the mappings that are used:
     the collation elements of each of them
     are those that the algorithm gives to the NFD of its code points,
     in each supported version
     (the theorem @('ducet-consistent-with-nfd')).
     These are 2,092 mappings in 16.0.0 and 17.0.0,
     and 2,096 in 18.0.0."))
  (or (endp mappings)
      (b* (((collation-element-mapping mapping) (car mappings))
           (nfd (nfd mapping.code-points ver)))
        (and (or (equal nfd mapping.code-points)
                 (equal (collation-element-array nfd ver) mapping.elements))
             (collation-element-mappings-consistent-with-nfd-p (cdr mappings)
                                                              ver))))
  :hooks nil)

(local (comp t)) ; GCL needs compiled recursion for the full list.

(defrulel ducet-consistent-with-nfd-at-version-fix
  (b* ((ver (version-fix ver)))
    (collation-element-mappings-consistent-with-nfd-p (ducet-mappings ver)
                                                      ver))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrule ducet-consistent-with-nfd
  (collation-element-mappings-consistent-with-nfd-p (ducet-mappings ver)
                                                    (version-fix ver))
  :use ducet-consistent-with-nfd-at-version-fix)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;;;;;;;;;;;;;;;;;;

(define collation-increasing-p ((cpss code-point-list-listp)
                                (ver versionp)
                                (options collation-options-p))
  :returns (yes/no booleanp)
  :parents (collation-examples)
  :short "Check if each list of code points of a list
          is below the next one, with options, in a version of Unicode."
  (b* ((ver (version-fix ver)))
    (or (endp cpss)
        (endp (cdr cpss))
        (and (equal (collation-compare (car cpss) (cadr cpss) ver options)
                    :less)
             (collation-increasing-p (cdr cpss) ver options))))
  :hooks ((:fix :args (ver))))

;;;;;;;;;;;;;;;;;;;;

(defconst *collation-table-12-words*
  ;; de luge, de Luge, de-luge, de-Luge, de<U+2010>luge, de<U+2010>Luge,
  ;; death, deluge, deLuge, demark
  (list (acl2::string=>nats "de luge")
        (acl2::string=>nats "de Luge")
        (acl2::string=>nats "de-luge")
        (acl2::string=>nats "de-Luge")
        (append (acl2::string=>nats "de") (list #x2010)
                (acl2::string=>nats "luge"))
        (append (acl2::string=>nats "de") (list #x2010)
                (acl2::string=>nats "Luge"))
        (acl2::string=>nats "death")
        (acl2::string=>nats "deluge")
        (acl2::string=>nats "deLuge")
        (acl2::string=>nats "demark")))

(defconst *collation-table-12-symbols*
  ;; <U+2620>happy, <U+2620>sad, <U+2661>happy, <U+2661>sad
  (list (cons #x2620 (acl2::string=>nats "happy"))
        (cons #x2620 (acl2::string=>nats "sad"))
        (cons #x2661 (acl2::string=>nats "happy"))
        (cons #x2661 (acl2::string=>nats "sad"))))

(defconst *collation-table-5-words*
  ;; cote, cot<e acute>, c<o circumflex>te, c<o circumflex>t<e acute>
  (list (acl2::string=>nats "cote")
        (list #x63 #x6F #x74 #xE9)
        (list #x63 #xF4 #x74 #x65)
        (list #x63 #xF4 #x74 #xE9)))

(defmacro collation-example-options (weighting strength &optional backward)
  `(make-collation-options
    :variable-weighting (,weighting)
    :strength (,strength)
    :backward-secondary ,backward))

(defsection collation-examples
  :parents (collation)
  :short "Examples of the Unicode Collation Algorithm."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples hold in each supported version.
     [UTS #10] says that the weights in its examples are illustrative,
     and those of the DUCET differ;
     the examples here check the orders and the levels of the differences,
     which do not depend on the weights,
     except for the implicit weights,
     which [UTS #10, Section 10.1.3] gives.")
   (xdoc::ul
    (xdoc::li
     "The four strings of [UTS #10, Figure 3]:
      @('cab') is below @('Cab') with a tertiary difference,
      @('Cab') below @('c&aacute;b') with a secondary difference,
      and @('c&aacute;b') below @('dab') with a primary difference.
      So two strings with a difference only at level 3
      compare as equal with the strength @(':secondary').")
    (xdoc::li
     "The orders of [UTS #10, Table 12],
      for the options @(':non-ignorable'), @(':blanked') and @(':shifted'),
      of ten strings that differ by the third character,
      a letter, a space, U+002D HYPHEN-MINUS or U+2010 HYPHEN,
      and by case, and of four strings
      that start with U+2620 SKULL AND CROSSBONES
      or U+2661 WHITE HEART SUIT.
      For the strings in which the option makes the variable characters
      ignorable at levels 1 to 3, the identical level orders them,
      as in the conformance test.
      The column for @(':shifted') is that of the DUCET;
      the column of [UTS #10, Table 12] for the CLDR
      is for a tailoring, which is not modeled.")
    (xdoc::li
     "The orders of [UTS #10, Table 5]:
      with the secondary weights forward, the first difference of accent
      decides, and @('cote'), @('cot&eacute;'), @('c&ocirc;te')
      and @('c&ocirc;t&eacute;') are in this order;
      with the secondary weights backward, the last one decides,
      and @('c&ocirc;te') comes before @('cot&eacute;').")
    (xdoc::li
     "With the secondary weights backward,
      @('cot&eacute;') U+FFFE @('c&ocirc;te')
      and @('c&ocirc;te') U+FFFE @('cot&eacute;').
      From 18.0.0 on, the weights of each segment
      that U+FFFE separates are reversed in place,
      so the first segments decide, as they do alone,
      and the first string is above the second.
      Before 18.0.0, the weights of the whole strings are reversed,
      so the last segments decide, and the first string is below
      [UTS #10, Section 7.3, S3.6 to S3.9, and Section 10.1.5].")
    (xdoc::li
     "U+4E00, a unified ideograph of the block CJK Unified Ideographs,
      has the implicit weights @('[.FB40.0020.0002][.CE00.0000.0000]'),
      which [UTS #10, Section 10.1.3] works out.")
    (xdoc::li
     "A discontiguous match [UTS #10, Section 7.2]:
      the DUCET has a contraction
      for U+0418 CYRILLIC CAPITAL LETTER I and U+0306 COMBINING BREVE,
      which are the NFD of U+0419 CYRILLIC CAPITAL LETTER SHORT I.
      In NFD, U+0323 COMBINING DOT BELOW goes between them,
      because its combining class, 220, is below the 230 of the breve;
      the breve is unblocked, and the contraction is found:
      the collation elements are those of the contraction,
      then those of the dot below.")))

  (defrulel collation-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (cab (acl2::string=>nats "cab"))
         (cab-capital (acl2::string=>nats "Cab"))
         (cab-acute (list #x63 #xE1 #x62))
         (dab (acl2::string=>nats "dab"))
         (words *collation-table-12-words*)
         (symbols *collation-table-12-symbols*)
         (accents *collation-table-5-words*)
         (merged1 (append (nth 1 accents) (list #xFFFE) (nth 2 accents)))
         (merged2 (append (nth 2 accents) (list #xFFFE) (nth 1 accents)))
         (forward (collation-example-options
                   collation-variable-weighting-non-ignorable
                   collation-strength-tertiary))
         (backward (collation-example-options
                    collation-variable-weighting-non-ignorable
                    collation-strength-tertiary
                    t))
         (non-ignorable (collation-example-options
                         collation-variable-weighting-non-ignorable
                         collation-strength-identical))
         (blanked (collation-example-options
                   collation-variable-weighting-blanked
                   collation-strength-identical))
         (shifted (collation-example-options
                   collation-variable-weighting-shifted
                   collation-strength-identical)))
      (and
       ;; Figure 3.
       (equal (collation-compare cab cab-capital ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-tertiary))
              :less)
       (equal (collation-compare cab cab-capital ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-secondary))
              :equal)
       (equal (collation-compare cab-capital cab-acute ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-secondary))
              :less)
       (equal (collation-compare cab-capital cab-acute ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-primary))
              :equal)
       (equal (collation-compare cab-acute dab ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-primary))
              :less)
       ;; Table 12.
       (collation-increasing-p words ver non-ignorable)
       (collation-increasing-p (list (nth 6 words) (nth 0 words) (nth 2 words)
                                     (nth 7 words) (nth 4 words) (nth 1 words)
                                     (nth 3 words) (nth 8 words) (nth 5 words)
                                     (nth 9 words))
                               ver
                               blanked)
       (collation-increasing-p (list (nth 6 words) (nth 0 words) (nth 2 words)
                                     (nth 4 words) (nth 7 words) (nth 1 words)
                                     (nth 3 words) (nth 5 words) (nth 8 words)
                                     (nth 9 words))
                               ver
                               shifted)
       (collation-increasing-p symbols ver non-ignorable)
       (collation-increasing-p (list (nth 0 symbols) (nth 2 symbols)
                                     (nth 1 symbols) (nth 3 symbols))
                               ver
                               blanked)
       (collation-increasing-p (list (nth 0 symbols) (nth 2 symbols)
                                     (nth 1 symbols) (nth 3 symbols))
                               ver
                               shifted)
       ;; Table 5.
       (collation-increasing-p accents ver forward)
       (collation-increasing-p (list (nth 0 accents) (nth 2 accents)
                                     (nth 1 accents) (nth 3 accents))
                               ver
                               backward)
       ;; Backward secondary weights with U+FFFE.
       (equal (collation-compare merged1 merged2 ver backward)
              (if (version<= (version-v18.0.0) ver) :greater :less))
       ;; Implicit weights.
       (equal (collation-element-array (list #x4E00) ver)
              (list (collation-element nil #xFB40 #x20 2)
                    (collation-element nil #xCE00 0 0)))
       ;; A discontiguous match.
       (equal (nfd (list #x0419 #x0323) ver)
              (list #x0418 #x0323 #x0306))
       (equal (collation-element-array (list #x0418 #x0323 #x0306) ver)
              (append (collation-element-array (list #x0418 #x0306) ver)
                      (collation-element-array (list #x0323) ver)))))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule collation-examples
    (b* ((cab (acl2::string=>nats "cab"))
         (cab-capital (acl2::string=>nats "Cab"))
         (cab-acute (list #x63 #xE1 #x62))
         (dab (acl2::string=>nats "dab"))
         (words *collation-table-12-words*)
         (symbols *collation-table-12-symbols*)
         (accents *collation-table-5-words*)
         (merged1 (append (nth 1 accents) (list #xFFFE) (nth 2 accents)))
         (merged2 (append (nth 2 accents) (list #xFFFE) (nth 1 accents)))
         (forward (collation-example-options
                   collation-variable-weighting-non-ignorable
                   collation-strength-tertiary))
         (backward (collation-example-options
                    collation-variable-weighting-non-ignorable
                    collation-strength-tertiary
                    t))
         (non-ignorable (collation-example-options
                         collation-variable-weighting-non-ignorable
                         collation-strength-identical))
         (blanked (collation-example-options
                   collation-variable-weighting-blanked
                   collation-strength-identical))
         (shifted (collation-example-options
                   collation-variable-weighting-shifted
                   collation-strength-identical)))
      (and
       (equal (collation-compare cab cab-capital ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-tertiary))
              :less)
       (equal (collation-compare cab cab-capital ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-secondary))
              :equal)
       (equal (collation-compare cab-capital cab-acute ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-secondary))
              :less)
       (equal (collation-compare cab-capital cab-acute ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-primary))
              :equal)
       (equal (collation-compare cab-acute dab ver
                                 (collation-example-options
                                  collation-variable-weighting-non-ignorable
                                  collation-strength-primary))
              :less)
       (collation-increasing-p words ver non-ignorable)
       (collation-increasing-p (list (nth 6 words) (nth 0 words) (nth 2 words)
                                     (nth 7 words) (nth 4 words) (nth 1 words)
                                     (nth 3 words) (nth 8 words) (nth 5 words)
                                     (nth 9 words))
                               ver
                               blanked)
       (collation-increasing-p (list (nth 6 words) (nth 0 words) (nth 2 words)
                                     (nth 4 words) (nth 7 words) (nth 1 words)
                                     (nth 3 words) (nth 5 words) (nth 8 words)
                                     (nth 9 words))
                               ver
                               shifted)
       (collation-increasing-p symbols ver non-ignorable)
       (collation-increasing-p (list (nth 0 symbols) (nth 2 symbols)
                                     (nth 1 symbols) (nth 3 symbols))
                               ver
                               blanked)
       (collation-increasing-p (list (nth 0 symbols) (nth 2 symbols)
                                     (nth 1 symbols) (nth 3 symbols))
                               ver
                               shifted)
       (collation-increasing-p accents ver forward)
       (collation-increasing-p (list (nth 0 accents) (nth 2 accents)
                                     (nth 1 accents) (nth 3 accents))
                               ver
                               backward)
       (equal (collation-compare merged1 merged2 ver backward)
              (if (version<= (version-v18.0.0) ver) :greater :less))
       (equal (collation-element-array (list #x4E00) ver)
              (list (collation-element nil #xFB40 #x20 2)
                    (collation-element nil #xCE00 0 0)))
       (equal (nfd (list #x0419 #x0323) ver)
              (list #x0418 #x0323 #x0306))
       (equal (collation-element-array (list #x0418 #x0323 #x0306) ver)
              (append (collation-element-array (list #x0418 #x0306) ver)
                      (collation-element-array (list #x0323) ver)))))
    :rule-classes nil
    :use collation-examples-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc collation-test-file
  :parents (collation)
  :short "The conformance test of the Unicode Collation Algorithm
          [UTS #10, Section 12.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The test is a set of files of lines,
     each a list of code points.
     The lines of a file are sorted:
     each line must compare as equal to the line before it, or above it,
     with the strength @(':identical'), with the DUCET,
     and with the option @(':non-ignorable')
     for @('CollationTest_NON_IGNORABLE_SHORT.txt')
     and @(':shifted') for @('CollationTest_SHIFTED_SHORT.txt').
     The files also have lines with surrogates,
     which [UTS #10, Section 12.2] allows an implementation to skip
     if it does not weight them as unassigned code points;
     here they are weighted so
     (see @(tsee implicit-collation-elements)), and are not skipped.")
   (xdoc::p
    "The book @('tests/collation-test') runs every line of the two files
     of each supported version:
     206,316 and 227,831 lines in 16.0.0,
     208,070 and 229,860 in 17.0.0,
     and 212,066 and 212,066 in 18.0.0;
     no line sorts below the line before it.")
   (xdoc::p
    "The files are in the archive @('data/tests/collation-test.tar.xz'),
     which holds the 14 MB of the files of the three versions in 235 KB,
     compressed with @('xz');
     the test reads them from it when it is certified
     (see the file @('README.md') of the library).")
   (xdoc::p
    "Since each line only has to be at or above the line before it,
     a comparison that finds two lines equal passes.
     The test also runs two variants of the comparison,
     and counts the lines that sort below the line before them,
     to show what the files test:")
   (xdoc::ul
    (xdoc::li
     "With the weight that U+FFFE has before UCA 18.0
      at the identical level
      (see @(tsee collation-identical-weights)):
      four lines of each file of 18.0.0, and none of the other versions.")
    (xdoc::li
     "Without the level separator before the identical level:
      4,737 lines of the file for @(':shifted') of 16.0.0,
      4,814 of 17.0.0 and 58 of 18.0.0,
      and none of the files for @(':non-ignorable').
      [UTS #10, Section 7.3, S3.10] says to append the NFD form
      after the weights of the other levels,
      and does not say to append a level separator before it,
      as S3.2 does before each level of weights;
      the conformance test needs one."))))
