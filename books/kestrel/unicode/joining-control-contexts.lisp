; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "joining-type")
(include-book "general-category")
(include-book "combining-classes")
(include-book "indic-syllabic-category")
(include-book "scripts")
(include-book "normalization")
(include-book "identifier-status")

(local (include-book "std/lists/top" :dir :system)) ; for DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ joining-control-contexts
  :parents (unicode)
  :short "The contexts in which an identifier may have
          U+200C ZERO WIDTH NON-JOINER or U+200D ZERO WIDTH JOINER
          [UTS #39, Section 3.1.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Some scripts need the joining controls
     U+200C ZERO WIDTH NON-JOINER (ZWNJ) and U+200D ZERO WIDTH JOINER (ZWJ)
     in the spelling of ordinary words
     (see @(see join-controls)).
     [UTS #39, Section 3.1.1] says that an implementation
     that allows them in identifiers
     must allow them only where they satisfy the conditions
     A1, A2 and B of [UTS #39, Section 3.1.1.1].
     Each condition is a regular expression around the joining control,
     in the notation of UnicodeSet, with these sets of code points:")
   (xdoc::ul
    (xdoc::li "@('$L = \\p{General_Category=Letter}'): the letters.")
    (xdoc::li "@('$LJ = [\\p{Joining_Type=Dual_Joining}'
               '\\p{Joining_Type=Left_Joining}]').")
    (xdoc::li "@('$RJ = [\\p{Joining_Type=Dual_Joining}'
               '\\p{Joining_Type=Right_Joining}]').")
    (xdoc::li "@('$T = \\p{Joining_Type=Transparent}').")
    (xdoc::li "@('$M = \\p{General_Category=Mn}'): the nonspacing marks.")
    (xdoc::li "@('$M1 = [\\p{General_Category=Mn}&\\p{CCC')&ne;@('0}]'),
               which the specification writes
               as @('$M') with a subscript 1:
               the nonspacing marks
               whose @('Canonical_Combining_Class') is not 0.")
    (xdoc::li "@('$V = \\p{Canonical_Combining_Class=Virama}'):
               the code points whose class is 9.")
    (xdoc::li "@('$D = \\p{Indic_Syllabic_Category=Vowel_Dependent}')."))
   (xdoc::p
    "The conditions are:")
   (xdoc::ul
    (xdoc::li "A1, for ZWNJ, which breaks the joining of two letters:
               @('/$LJ $T* ZWNJ $RJ/') in the revision of [UTS #39]
               for Unicode 18.0.0,
               and @('/$LJ $T* ZWNJ $T* $RJ/') in the revisions
               for Unicode 16.0.0 and 17.0.0.")
    (xdoc::li "A2, for ZWNJ after a virama:
               @('/$L $M* $V $M1* ZWNJ $M1* $L/').")
    (xdoc::li "B, for ZWJ after a virama,
               when a dependent vowel does not follow:
               @('/$L $M* $V $M1* ZWJ (?!$D)/')."))
   (xdoc::p
    "Each condition also has two global conditions:
     the sequence that the regular expression specifies
     must consist of the characters of a single script,
     after the characters whose @('Script') is
     @('Common') or @('Inherited') are ignored,
     and it must be in NFC.
     The specification adds that an identifier that is not in NFC
     is to be put in NFC before it is tested.
     The examples of the specification are a Persian word,
     a Malayalam word and the name of Sri Lanka in Sinhala:
     see @(see joining-control-contexts-examples).")
   (xdoc::p
    "We model the sets of code points with @(tsee joining-context-set),
     the regular expressions with @(tsee joining-context-pattern),
     whose matches are given by @(tsee joining-context-matches),
     and the conditions with @(tsee zwnj-rule-a1-p),
     @(tsee zwnj-rule-a2-p) and @(tsee zwj-rule-b-p),
     which look at the code points before and after a joining control.
     A regular expression may match in several ways,
     and the condition holds if one of the matches
     satisfies the global conditions.
     @(tsee joining-controls-allowed-p) checks
     every joining control of a list of code points.")
   (xdoc::p
    "Domain names have their own rules for the joining controls,
     which are in @(see contextj).
     [UTS #39, Section 3.1.1.1] compares its conditions with them;
     see @(see joining-control-contexts-theorems)."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum joining-context-set
  :short "Fixtype of the sets of code points
          in the conditions on the joining controls."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the sets of [UTS #39, Section 3.1.1.1]:
     @(':letter') is @('$L'),
     @(':left-joining') is @('$LJ'),
     @(':right-joining') is @('$RJ'),
     @(':transparent') is @('$T'),
     @(':mark') is @('$M'),
     @(':mark-with-class') is @('$M1'),
     @(':virama') is @('$V'),
     and @(':vowel-dependent') is @('$D').
     See @(tsee joining-context-set-contains-p)."))
  (:letter ())
  (:left-joining ())
  (:right-joining ())
  (:transparent ())
  (:mark ())
  (:mark-with-class ())
  (:virama ())
  (:vowel-dependent ())
  :pred joining-context-set-p)

;;;;;;;;;;;;;;;;;;;;

(define joining-context-set-contains-p ((set joining-context-set-p)
                                        (cp code-point-p)
                                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a set of code points of the conditions
          on the joining controls contains a code point,
          in a version of Unicode."
  (joining-context-set-case
   set
   :letter (general-category-letter-p (code-point-general-category cp ver))
   :left-joining (b* ((jt (code-point-joining-type cp ver)))
                   (or (equal jt (joining-type-dual-joining))
                       (equal jt (joining-type-left-joining))))
   :right-joining (b* ((jt (code-point-joining-type cp ver)))
                    (or (equal jt (joining-type-dual-joining))
                        (equal jt (joining-type-right-joining))))
   :transparent (equal (code-point-joining-type cp ver)
                       (joining-type-transparent))
   :mark (equal (code-point-general-category cp ver)
                (general-category-nonspacing-mark))
   :mark-with-class (and (equal (code-point-general-category cp ver)
                                (general-category-nonspacing-mark))
                         (not (equal (canonical-combining-class cp ver) 0)))
   :virama (equal (canonical-combining-class cp ver) 9)
   :vowel-dependent (equal (code-point-indic-syllabic-category cp ver)
                           (indic-syllabic-category-vowel-dependent)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum joining-context-item
  :short "Fixtype of the items of the regular expressions
          in the conditions on the joining controls."
  :long
  (xdoc::topstring
   (xdoc::p
    "An item is a set of code points, which matches one code point,
     or a set followed by @('*'), which matches any number of them.
     The regular expressions of [UTS #39, Section 3.1.1.1]
     are sequences of such items around the joining control:
     see @(tsee joining-context-pattern)."))
  (:one ((set joining-context-set)))
  (:star ((set joining-context-set)))
  :pred joining-context-item-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist joining-context-pattern
  :short "Fixtype of the regular expressions
          in the conditions on the joining controls."
  :long
  (xdoc::topstring
   (xdoc::p
    "A regular expression is a sequence of items
     (see @(tsee joining-context-item)),
     which matches a sequence of code points
     that their matches make up, one after the other.
     The macro @('joining-context-pattern*') writes one
     in the notation of [UTS #39, Section 3.1.1.1]:
     for example, @('(joining-context-pattern* $LJ $T*)') is @('$LJ $T*')."))
  :elt-type joining-context-item
  :true-listp t
  :elementp-of-nil nil
  :pred joining-context-pattern-p)

;;;;;;;;;;;;;;;;;;;;

(defsection joining-context-pattern*
  :short "Write a regular expression of the conditions
          on the joining controls in the notation of the specification."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each argument is one of the symbols
     @('$L'), @('$LJ'), @('$RJ'), @('$T'), @('$M'), @('$M1'), @('$V')
     and @('$D'), for the sets of [UTS #39, Section 3.1.1.1]
     optionally followed by @('*').
     The macro expands to the list of the items."))

  (defconst *joining-context-set-names*
    '(("$L" . joining-context-set-letter)
      ("$LJ" . joining-context-set-left-joining)
      ("$RJ" . joining-context-set-right-joining)
      ("$T" . joining-context-set-transparent)
      ("$M" . joining-context-set-mark)
      ("$M1" . joining-context-set-mark-with-class)
      ("$V" . joining-context-set-virama)
      ("$D" . joining-context-set-vowel-dependent)))

  (defun joining-context-item-forms (items)
    (declare (xargs :mode :program))
    (if (atom items)
        nil
      (b* ((name (symbol-name (car items)))
           (len (length name))
           (starp (and (< 0 len)
                       (eql (char name (1- len)) #\*)))
           (base (if starp (subseq name 0 (1- len)) name))
           (constructor (cdr (assoc-equal base *joining-context-set-names*)))
           ((unless constructor)
            (er hard 'joining-context-pattern*
                "~x0 is not one of the sets of the joining contexts."
                (car items))))
        (cons (if starp
                  `(joining-context-item-star (,constructor))
                `(joining-context-item-one (,constructor)))
              (joining-context-item-forms (cdr items))))))

  (defmacro joining-context-pattern* (&rest items)
    `(list ,@(joining-context-item-forms items))))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-cons-to-each ((cp code-point-p)
                                      (lists code-point-list-listp))
  :returns (new-lists code-point-list-listp)
  :short "Put a code point in front of each of a list of lists
          of code points."
  (if (endp lists)
      nil
    (cons (cons (code-point-fix cp)
                (code-point-list-fix (car lists)))
          (joining-context-cons-to-each cp (cdr lists))))
  :hooks (:fix)
  ///
  (defrule consp-of-joining-context-cons-to-each
    (equal (consp (joining-context-cons-to-each cp lists))
           (consp lists))
    :expand ((joining-context-cons-to-each cp lists))))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-matches ((pattern joining-context-pattern-p)
                                 (cps code-point-listp)
                                 (ver versionp))
  :returns (matches code-point-list-listp)
  :short "The prefixes of a list of code points
          that a regular expression of the conditions
          on the joining controls matches,
          in the order in which they are tried, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the order in which a backtracking matcher tries the matches:
     for an item @('X*'), more iterations before fewer.
     The empty regular expression matches the empty prefix."))
  (b* (((when (endp pattern)) (list nil))
       (item (joining-context-item-fix (car pattern))))
    (joining-context-item-case
     item
     :one (if (and (consp cps)
                   (joining-context-set-contains-p item.set (car cps) ver))
              (joining-context-cons-to-each
               (car cps)
               (joining-context-matches (cdr pattern) (cdr cps) ver))
            nil)
     :star (append (if (and (consp cps)
                            (joining-context-set-contains-p item.set
                                                            (car cps)
                                                            ver))
                       (joining-context-cons-to-each
                        (car cps)
                        (joining-context-matches pattern (cdr cps) ver))
                     nil)
                   (joining-context-matches (cdr pattern) cps ver))))
  :measure (acl2::nat-list-measure (list (len cps) (len pattern)))
  :ruler-extenders :all
  :hints (("Goal" :in-theory (enable len nfix)))
  :verify-guards :after-returns
  :hooks nil

  ///

  (defrule joining-context-matches-when-not-consp
    (implies (and (syntaxp (not (equal cps ''nil)))
                  (not (consp (double-rewrite cps))))
             (equal (joining-context-matches pattern cps ver)
                    (joining-context-matches pattern nil ver)))
    :induct (len pattern)
    :enable len
    :expand ((joining-context-matches pattern cps ver)
             (joining-context-matches pattern nil ver)))

  (fty::deffixequiv joining-context-matches
    :hints (("Goal"
             :induct (joining-context-matches pattern cps ver)
             :in-theory (enable joining-context-matches)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define joining-context-scripts ((cps code-point-listp) (ver versionp))
  :returns (scripts script-listp)
  :short "The @('Script') values of the code points of a list,
          except @('Common') and @('Inherited'), in a version of Unicode."
  (b* (((when (endp cps)) nil)
       (script (code-point-script (car cps) ver))
       (scripts (joining-context-scripts (cdr cps) ver)))
    (if (or (equal script (script-common))
            (equal script (script-inherited)))
        scripts
      (cons script scripts)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-conditions-p ((cps code-point-listp)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a sequence of code points
          satisfies the global conditions of the conditions
          on the joining controls, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points other than those of @('Common') and @('Inherited')
     are all of the same script,
     and the sequence is in NFC (see @(tsee nfc-memberp))
     [UTS #39, Section 3.1.1.1]."))
  (and (<= (len (remove-duplicates-equal (joining-context-scripts cps ver)))
           1)
       (nfc-memberp cps ver))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-some-right-p ((left code-point-listp)
                                      (rights code-point-list-listp)
                                      (joiner code-point-p)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if one of a list of matches after a joining control,
          with a match before it,
          gives a sequence that satisfies the global conditions,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The match before the joining control is in reverse order,
     the closest code point first."))
  (and (consp rights)
       (or (joining-context-conditions-p
            (append (rev (code-point-list-fix left))
                    (cons (code-point-fix joiner)
                          (code-point-list-fix (car rights))))
            ver)
           (joining-context-some-right-p left (cdr rights) joiner ver)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-some-match-p ((lefts code-point-list-listp)
                                      (rights code-point-list-listp)
                                      (joiner code-point-p)
                                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if one of a list of matches before a joining control
          and one of a list of matches after it
          give a sequence that satisfies the global conditions,
          in a version of Unicode."
  (and (consp lefts)
       (or (joining-context-some-right-p (car lefts) rights joiner ver)
           (joining-context-some-match-p (cdr lefts) rights joiner ver)))
  :hooks (:fix)
  ///
  (defrule consp-when-joining-context-some-match-p
    (implies (joining-context-some-match-p lefts rights joiner ver)
             (and (consp lefts)
                  (consp rights)))
    :rule-classes :forward-chaining
    :induct (len lefts)
    :enable (joining-context-some-right-p len)))

;;;;;;;;;;;;;;;;;;;;

(define joining-context-rule-p ((left joining-context-pattern-p)
                                (joiner code-point-p)
                                (right joining-context-pattern-p)
                                (before code-point-listp)
                                (after code-point-listp)
                                (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a joining control is in a context
          that a regular expression describes,
          with the global conditions, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The regular expression is @('LEFT JOINER RIGHT'),
     where @('JOINER') is the joining control.
     The code points before the joining control
     are in reverse order, the closest one first,
     so @('LEFT') is matched in reverse order against them;
     the code points after it are in order.
     The condition holds if a match of @('LEFT') and a match of @('RIGHT')
     give, with the joining control between them,
     a sequence that satisfies the global conditions
     (see @(tsee joining-context-conditions-p))."))
  (joining-context-some-match-p
   (joining-context-matches (rev (joining-context-pattern-fix left))
                            before
                            ver)
   (joining-context-matches right after ver)
   joiner
   ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define zwnj-rule-a1-p ((before code-point-listp)
                        (after code-point-listp)
                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a ZWNJ satisfies the condition A1
          [UTS #39, Section 3.1.1.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The condition is @('/$LJ $T* ZWNJ $RJ/') for Unicode 18.0.0
     and @('/$LJ $T* ZWNJ $T* $RJ/') for Unicode 16.0.0 and 17.0.0.
     The code points before the ZWNJ are in reverse order,
     the closest one first."))
  (joining-context-rule-p (joining-context-pattern* $LJ $T*)
                          #x200C
                          (if (version<= (version-v18.0.0) ver)
                              (joining-context-pattern* $RJ)
                            (joining-context-pattern* $T* $RJ))
                          before
                          after
                          ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define zwnj-rule-a2-p ((before code-point-listp)
                        (after code-point-listp)
                        (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a ZWNJ satisfies the condition A2
          [UTS #39, Section 3.1.1.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The condition is @('/$L $M* $V $M1* ZWNJ $M1* $L/').
     The code points before the ZWNJ are in reverse order,
     the closest one first."))
  (joining-context-rule-p (joining-context-pattern* $L $M* $V $M1*)
                          #x200C
                          (joining-context-pattern* $M1* $L)
                          before
                          after
                          ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define zwj-rule-b-p ((before code-point-listp)
                      (after code-point-listp)
                      (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a ZWJ satisfies the condition B
          [UTS #39, Section 3.1.1.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The condition is @('/$L $M* $V $M1* ZWJ (?!$D)/'):
     the sequence that it specifies ends with the ZWJ,
     and the code point after the ZWJ, if there is one,
     must not be in @('$D').
     The code points before the ZWJ are in reverse order,
     the closest one first."))
  (and (joining-context-rule-p (joining-context-pattern* $L $M* $V $M1*)
                               #x200D
                               nil
                               before
                               after
                               ver)
       (not (and (consp after)
                 (joining-context-set-contains-p
                  (joining-context-set-vowel-dependent)
                  (car after)
                  ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define joining-controls-allowed-from-p ((before code-point-listp)
                                         (after code-point-listp)
                                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every joining control of a list of code points,
          after some code points, is in an allowed context,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before are in reverse order,
     the closest one first.
     A ZWNJ must satisfy A1 or A2, and a ZWJ must satisfy B."))
  (b* (((when (endp after)) t)
       (cp (code-point-fix (car after)))
       (rest (cdr after))
       (ok (cond ((equal cp #x200C) (or (zwnj-rule-a1-p before rest ver)
                                        (zwnj-rule-a2-p before rest ver)))
                 ((equal cp #x200D) (zwj-rule-b-p before rest ver))
                 (t t))))
    (and ok
         (joining-controls-allowed-from-p (cons cp
                                                (code-point-list-fix before))
                                          rest
                                          ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  ///
  (defruledl joining-controls-allowed-from-p-fix-lemma
    (and (equal (joining-controls-allowed-from-p
                 before (code-point-list-fix after) ver)
                (joining-controls-allowed-from-p before after ver))
         (equal (joining-controls-allowed-from-p
                 (code-point-list-fix before) after ver)
                (joining-controls-allowed-from-p before after ver))
         (equal (joining-controls-allowed-from-p
                 before after (version-fix ver))
                (joining-controls-allowed-from-p before after ver)))
    :induct (joining-controls-allowed-from-p before after ver)
    :enable joining-controls-allowed-from-p
    :expand ((joining-controls-allowed-from-p
              before (code-point-list-fix after) ver)))
  (fty::deffixequiv joining-controls-allowed-from-p
    :hints (("Goal" :use joining-controls-allowed-from-p-fix-lemma))))

;;;;;;;;;;;;;;;;;;;;

(define joining-controls-allowed-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every joining control of a list of code points
          is in a context that the conditions A1, A2 and B allow
          [UTS #39, Section 3.1.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every ZWNJ must satisfy A1 or A2 (see @(tsee zwnj-rule-a1-p)
     and @(tsee zwnj-rule-a2-p)),
     and every ZWJ must satisfy B (see @(tsee zwj-rule-b-p)).
     The specification says that an identifier is put in NFC
     before it is tested; this predicate tests the list as it is."))
  (joining-controls-allowed-from-p nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ contextj
  :short "The rules CONTEXTJ for the joining controls in domain names
          [RFC 5892, Appendix A]."
  :long
  (xdoc::topstring
   (xdoc::p
    "IDNA2008 allows the joining controls in a label of a domain name
     only in the contexts of the rules CONTEXTJ
     of [RFC 5892, Appendix A.1 and A.2].
     A ZWJ must follow a code point whose @('Canonical_Combining_Class')
     is @('Virama'), which is the class 9.
     So must a ZWNJ, unless the regular expression
     @('(Joining_Type:{L,D})(Joining_Type:T)*\\u200C'
     '(Joining_Type:T)*(Joining_Type:{R,D})') matches around it.
     The sets of that regular expression are
     @('$LJ'), @('$T') and @('$RJ')
     of [UTS #39, Section 3.1.1.1] (see @(see joining-control-contexts)),
     which is how we write it.
     The rules call the code point that is tested @('cp'),
     and do not say more about where the regular expression matches;
     we take its @('\\u200C') to be @('cp'),
     as the code of ICU for IDNA does
     (see @(see joining-control-contexts-theorems))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(define contextj-zwnj-p ((before code-point-listp)
                         (after code-point-listp)
                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a ZWNJ satisfies its rule CONTEXTJ
          [RFC 5892, Appendix A.1], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the ZWNJ are in reverse order,
     the closest one first."))
  (or (and (consp before)
           (equal (canonical-combining-class (car before) ver) 9))
      (and (consp (joining-context-matches
                   (rev (joining-context-pattern* $LJ $T*))
                   before
                   ver))
           (consp (joining-context-matches
                   (joining-context-pattern* $T* $RJ)
                   after
                   ver))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define contextj-zwj-p ((before code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a ZWJ satisfies its rule CONTEXTJ
          [RFC 5892, Appendix A.2], in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the ZWJ are in reverse order,
     the closest one first."))
  (and (consp before)
       (equal (canonical-combining-class (car before) ver) 9))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define contextj-from-p ((before code-point-listp)
                         (after code-point-listp)
                         (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every joining control of a list of code points,
          after some code points, satisfies its rule CONTEXTJ,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before are in reverse order,
     the closest one first."))
  (b* (((when (endp after)) t)
       (cp (code-point-fix (car after)))
       (rest (cdr after))
       (ok (cond ((equal cp #x200C) (contextj-zwnj-p before rest ver))
                 ((equal cp #x200D) (contextj-zwj-p before ver))
                 (t t))))
    (and ok
         (contextj-from-p (cons cp (code-point-list-fix before)) rest ver)))
  :measure (len after)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  ///
  (defruledl contextj-from-p-fix-lemma
    (and (equal (contextj-from-p before (code-point-list-fix after) ver)
                (contextj-from-p before after ver))
         (equal (contextj-from-p (code-point-list-fix before) after ver)
                (contextj-from-p before after ver))
         (equal (contextj-from-p before after (version-fix ver))
                (contextj-from-p before after ver)))
    :induct (contextj-from-p before after ver)
    :enable contextj-from-p
    :expand ((contextj-from-p before (code-point-list-fix after) ver)))
  (fty::deffixequiv contextj-from-p
    :hints (("Goal" :use contextj-from-p-fix-lemma))))

;;;;;;;;;;;;;;;;;;;;

(define contextj-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if every joining control of a label
          satisfies its rule CONTEXTJ [RFC 5892, Appendix A],
          in a version of Unicode."
  (contextj-from-p nil cps ver)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-context-matches-theorems
  :short "Theorems about the matches of the regular expressions
          of the conditions on the joining controls."

  (defrule joining-context-matches-when-star
    (implies (and (consp pattern)
                  (equal (joining-context-item-kind (car pattern)) :star)
                  (joining-context-matches (cdr pattern) cps ver))
             (joining-context-matches pattern cps ver))
    :expand ((joining-context-matches pattern cps ver)))

  (defrule joining-context-matches-when-one
    (implies (and (consp pattern)
                  (equal (joining-context-item-kind (car pattern)) :one)
                  (consp (joining-context-matches pattern cps ver)))
             (and (consp cps)
                  (joining-context-set-contains-p
                   (joining-context-item-one->set (car pattern))
                   (car cps)
                   ver)))
    :rule-classes nil
    :expand ((joining-context-matches pattern cps ver)))

  (defrule joining-context-matches-when-star-not-first
    (implies (and (consp pattern)
                  (equal (joining-context-item-kind (car pattern)) :star)
                  (consp (joining-context-matches pattern cps ver))
                  (not (and (consp cps)
                            (joining-context-set-contains-p
                             (joining-context-item-star->set (car pattern))
                             (car cps)
                             ver))))
             (consp (joining-context-matches (cdr pattern) cps ver)))
    :rule-classes nil
    :expand ((joining-context-matches pattern cps ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-control-contexts-theorems
  :short "How the conditions on the joining controls in identifiers
          compare with the rules CONTEXTJ."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #39, Section 3.1.1.1] compares its conditions
     with the rules CONTEXTJ (see @(see contextj)).
     Its revisions for Unicode 16.0.0 and 17.0.0 say that they are similar.
     Its revision for Unicode 18.0.0 says that they are more restrictive,
     so that an identifier that satisfies them
     also satisfies the rules CONTEXTJ.")
   (xdoc::p
    "That holds for A1 in every supported version:
     its regular expression is that of the rule for ZWNJ
     for Unicode 16.0.0 and 17.0.0,
     and matches less for 18.0.0
     (see @('contextj-zwnj-p-when-zwnj-rule-a1-p')).
     For A2 and B, the code point right before the joining control
     is a virama or a mark of @('$M1')
     (see @('joining-control-after-virama-or-mark-when-rule-a2-or-b')),
     and the rules CONTEXTJ hold when it is a virama,
     whose class is 9;
     for B, only then
     (see @('contextj-zwj-p-when-zwj-rule-b-p')).
     NFC allows a mark of @('$M1') after a virama
     when the class of the mark is 9 or more.
     So the statement does not hold when a mark whose class is more than 9
     comes between the virama and the joining control:
     U+0915 U+094D U+0301 U+200D
     (DEVANAGARI LETTER KA, DEVANAGARI SIGN VIRAMA,
     COMBINING ACUTE ACCENT, ZWJ)
     satisfies B, and U+0915 U+094D U+0301 U+200C U+0915 satisfies A2,
     but neither satisfies the rules CONTEXTJ,
     in any supported version.
     The @('Identifier_Status') of U+0915, U+094D and U+0301
     is @('Allowed')
     (see @('joining-controls-allowed-p-and-not-contextj-p')).")
   (xdoc::p
    "The file @('validation/icu-oracle.py') compares @(tsee contextj-p)
     with the rules CONTEXTJ of ICU, for each version."))

  (defrule contextj-zwnj-p-when-zwnj-rule-a1-p
    (implies (zwnj-rule-a1-p before after ver)
             (contextj-zwnj-p before after ver))
    :enable (zwnj-rule-a1-p
             joining-context-rule-p
             contextj-zwnj-p))

  (defrule joining-control-after-virama-or-mark-when-rule-a2-or-b
    (implies (or (zwnj-rule-a2-p before after ver)
                 (zwj-rule-b-p before after ver))
             (and (consp before)
                  (or (joining-context-set-contains-p
                       (joining-context-set-virama) (car before) ver)
                      (joining-context-set-contains-p
                       (joining-context-set-mark-with-class)
                       (car before)
                       ver))))
    :rule-classes nil
    :enable (zwnj-rule-a2-p
             zwj-rule-b-p
             joining-context-rule-p)
    :use ((:instance joining-context-matches-when-star-not-first
                     (pattern (rev (joining-context-pattern*
                                    $L $M* $V $M1*)))
                     (cps before))
          (:instance joining-context-matches-when-one
                     (pattern (cdr (rev (joining-context-pattern*
                                         $L $M* $V $M1*))))
                     (cps before))))

  (defrule contextj-zwj-p-when-zwj-rule-b-p
    (implies (zwj-rule-b-p before after ver)
             (equal (contextj-zwj-p before ver)
                    (equal (canonical-combining-class (car before) ver) 9)))
    :enable contextj-zwj-p
    :use joining-control-after-virama-or-mark-when-rule-a2-or-b)

  (defrule contextj-zwnj-p-when-zwnj-rule-a2-p-after-virama
    (implies (and (zwnj-rule-a2-p before after ver)
                  (equal (canonical-combining-class (car before) ver) 9))
             (contextj-zwnj-p before after ver))
    :enable contextj-zwnj-p
    :use joining-control-after-virama-or-mark-when-rule-a2-or-b)

  (defrulel joining-controls-allowed-p-and-not-contextj-p-at-version-fix
    (b* ((ver (version-fix ver)))
      (and (joining-controls-allowed-p (list #x0915 #x094D #x0301 #x200D) ver)
           (not (contextj-p (list #x0915 #x094D #x0301 #x200D) ver))
           (joining-controls-allowed-p
            (list #x0915 #x094D #x0301 #x200C #x0915) ver)
           (not (contextj-p (list #x0915 #x094D #x0301 #x200C #x0915) ver))
           (identifier-allowed-p #x0915 ver)
           (identifier-allowed-p #x094D ver)
           (identifier-allowed-p #x0301 ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule joining-controls-allowed-p-and-not-contextj-p
    (and (joining-controls-allowed-p (list #x0915 #x094D #x0301 #x200D) ver)
         (not (contextj-p (list #x0915 #x094D #x0301 #x200D) ver))
         (joining-controls-allowed-p
          (list #x0915 #x094D #x0301 #x200C #x0915) ver)
         (not (contextj-p (list #x0915 #x094D #x0301 #x200C #x0915) ver))
         (identifier-allowed-p #x0915 ver)
         (identifier-allowed-p #x094D ver)
         (identifier-allowed-p #x0301 ver))
    :rule-classes nil
    :use joining-controls-allowed-p-and-not-contextj-p-at-version-fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection joining-control-contexts-examples
  :short "Examples of the joining controls in identifiers."
  :long
  (xdoc::topstring
   (xdoc::p
    "The examples of [UTS #39, Section 3.1.1.1]
     satisfy the conditions and the rules CONTEXTJ,
     in every supported version:")
   (xdoc::ul
    (xdoc::li "For A1, the Persian word
               U+0646 U+0627 U+0645 U+0647 U+200C U+0627 U+06CC
               (NOON, ALEF, MEEM, HEH, ZWNJ, ALEF, FARSI YEH),
               which means a letter;
               without the ZWNJ, it means names of.")
    (xdoc::li "For A2, the Malayalam word for eyewitness,
               U+0D26 U+0D43 U+0D15 U+0D4D U+200C U+0D38 U+0D3E U+0D15
               U+0D4D U+0D37 U+0D3F,
               with a ZWNJ after the first virama.")
    (xdoc::li "For B, the name of Sri Lanka in Sinhala,
               U+0DC1 U+0DCA U+200D U+0DBB U+0DD3 U+0DBD U+0D82 U+0D9A
               U+0DCF,
               with a ZWJ after the virama U+0DCA
               and without the space of the specification,
               which an identifier does not have."))
   (xdoc::p
    "These do not satisfy the conditions, in every supported version:
     U+0915 U+200D, which has no virama;
     U+0915 U+094D U+200D U+093E,
     whose ZWJ is followed by a dependent vowel;
     U+0061 U+094D U+200D,
     whose letter is Latin and whose virama is Devanagari;
     and U+0915 U+094D U+093C U+200D,
     whose nukta, of class 7, follows the virama, of class 9,
     which is not NFC.
     The first three satisfy the rules CONTEXTJ,
     because their joining control comes after a virama;
     the last does not.")
   (xdoc::p
    "U+0628 U+200C U+064E U+0628
     (BEH, ZWNJ, FATHA, BEH) satisfies A1 for Unicode 16.0.0 and 17.0.0,
     whose A1 allows transparent code points after the ZWNJ,
     and not for 18.0.0, whose A1 does not;
     it satisfies the rules CONTEXTJ in every supported version."))

  (defrulel joining-control-contexts-examples-at-version-fix
    (b* ((ver (version-fix ver))
         (persian (list #x0646 #x0627 #x0645 #x0647 #x200C #x0627 #x06CC))
         (malayalam (list #x0D26 #x0D43 #x0D15 #x0D4D #x200C #x0D38 #x0D3E
                          #x0D15 #x0D4D #x0D37 #x0D3F))
         (sinhala (list #x0DC1 #x0DCA #x200D #x0DBB #x0DD3 #x0DBD #x0D82
                        #x0D9A #x0DCF)))
      (and (joining-controls-allowed-p persian ver)
           (contextj-p persian ver)
           (joining-controls-allowed-p malayalam ver)
           (contextj-p malayalam ver)
           (joining-controls-allowed-p sinhala ver)
           (contextj-p sinhala ver)
           (not (joining-controls-allowed-p (list #x0915 #x200D) ver))
           (not (joining-controls-allowed-p
                 (list #x0915 #x094D #x200D #x093E) ver))
           (contextj-p (list #x0915 #x094D #x200D #x093E) ver)
           (not (joining-controls-allowed-p (list #x0061 #x094D #x200D) ver))
           (contextj-p (list #x0061 #x094D #x200D) ver)
           (not (joining-controls-allowed-p
                 (list #x0915 #x094D #x093C #x200D) ver))
           (not (contextj-p (list #x0915 #x094D #x093C #x200D) ver))
           (equal (joining-controls-allowed-p
                   (list #x0628 #x200C #x064E #x0628) ver)
                  (not (version<= (version-v18.0.0) ver)))
           (contextj-p (list #x0628 #x200C #x064E #x0628) ver)))
    :rule-classes nil
    :enable version-fix-in-terms-of-version-case)

  (defrule joining-control-contexts-examples
    (b* ((persian (list #x0646 #x0627 #x0645 #x0647 #x200C #x0627 #x06CC))
         (malayalam (list #x0D26 #x0D43 #x0D15 #x0D4D #x200C #x0D38 #x0D3E
                          #x0D15 #x0D4D #x0D37 #x0D3F))
         (sinhala (list #x0DC1 #x0DCA #x200D #x0DBB #x0DD3 #x0DBD #x0D82
                        #x0D9A #x0DCF)))
      (and (joining-controls-allowed-p persian ver)
           (contextj-p persian ver)
           (joining-controls-allowed-p malayalam ver)
           (contextj-p malayalam ver)
           (joining-controls-allowed-p sinhala ver)
           (contextj-p sinhala ver)
           (not (joining-controls-allowed-p (list #x0915 #x200D) ver))
           (not (joining-controls-allowed-p
                 (list #x0915 #x094D #x200D #x093E) ver))
           (contextj-p (list #x0915 #x094D #x200D #x093E) ver)
           (not (joining-controls-allowed-p (list #x0061 #x094D #x200D) ver))
           (contextj-p (list #x0061 #x094D #x200D) ver)
           (not (joining-controls-allowed-p
                 (list #x0915 #x094D #x093C #x200D) ver))
           (not (contextj-p (list #x0915 #x094D #x093C #x200D) ver))
           (equal (joining-controls-allowed-p
                   (list #x0628 #x200C #x064E #x0628) ver)
                  (not (version<= (version-v18.0.0) ver)))
           (contextj-p (list #x0628 #x200C #x064E #x0628) ver)))
    :rule-classes nil
    :use joining-control-contexts-examples-at-version-fix))
