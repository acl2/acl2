; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "translation")

(include-book "kestrel/unicode/regular-expression-ordered-captures" :dir :system)

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-capture-numbers ((first natp) (count natp))
  :returns (numbers nat-listp)
  :parents (regex-translation-theorems)
  :short "The numbers of some capture groups that follow one another,
          from the number of the first one."
  (if (zp count)
      nil
    (cons (lnfix first)
          (regex-capture-numbers (+ 1 (lnfix first)) (- count 1))))
  :hooks nil

  ///

  (fty::deffixequiv regex-capture-numbers
    :hints (("Goal"
             :induct (regex-capture-numbers first count)
             :in-theory (enable nfix zp)
             :expand ((regex-capture-numbers first count)
                      (regex-capture-numbers (nfix first) count)
                      (regex-capture-numbers first (nfix count)))))))

;;;;;;;;;;;;;;;;;;;;

(defrulel nfix-when-natp
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

(defrulel regex-capture-numbers-of-+
  (implies (and (natp count1)
                (natp count2))
           (equal (regex-capture-numbers first (+ count1 count2))
                  (append (regex-capture-numbers first count1)
                          (regex-capture-numbers (+ (nfix first) count1)
                                                 count2))))
  :induct (regex-capture-numbers first count1)
  :enable (regex-capture-numbers fix natp zp))

(defrulel regex-pattern-list-capture-count-when-not-consp
  (implies (not (consp patterns))
           (equal (regex-pattern-list-capture-count patterns)
                  0))
  :enable regex-pattern-list-capture-count)

; The numbers of the groups of the regular expressions
; that the translation makes.

(defrulel group-indices-of-constructors
  (and (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-empty))
              nil)
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-class class))
              nil)
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-concat left right))
              (append (unicode::regular-expression-group-indices left)
                      (unicode::regular-expression-group-indices right)))
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-alt left right))
              (append (unicode::regular-expression-group-indices left)
                      (unicode::regular-expression-group-indices right)))
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-plus sub greedy))
              (unicode::regular-expression-group-indices sub))
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-repeat sub min max greedy))
              (unicode::regular-expression-group-indices sub))
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-group index sub))
              (cons (nfix index)
                    (unicode::regular-expression-group-indices sub)))
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-preceded-by class))
              nil)
       (equal (unicode::regular-expression-group-indices
               (unicode::regular-expression-followed-by class))
              nil))
  :expand ((unicode::regular-expression-group-indices
            (unicode::regular-expression-preceded-by class))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-followed-by class))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-empty))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-class class))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-concat left right))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-alt left right))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-plus sub greedy))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-repeat sub min max greedy))
           (unicode::regular-expression-group-indices
            (unicode::regular-expression-group index sub))))

(defrulel group-indices-of-regex-literal-translation
  (equal (unicode::regular-expression-group-indices
          (mv-nth 1 (regex-literal-translation char fixed-hex flags)))
         nil)
  :enable regex-literal-translation)

(defrulel group-indices-of-regex-dot-translation
  (equal (unicode::regular-expression-group-indices
          (mv-nth 1 (regex-dot-translation flags)))
         nil)
  :enable regex-dot-translation)

(defrulel group-indices-of-regex-assertion-translation
  (equal (unicode::regular-expression-group-indices
          (regex-assertion-translation kind flags))
         nil)
  :enable (regex-assertion-translation
           unicode::regular-expression-class-boundary
           unicode::regular-expression-not-class-boundary
           unicode::regular-expression-class-start
           unicode::regular-expression-class-end
           unicode::regular-expression-not-preceded-by
           unicode::regular-expression-not-followed-by))

(defrulel group-indices-of-regex-repetition-translation
  (b* (((mv erp regex)
        (regex-repetition-translation sub operator lazy flags)))
    (implies (not erp)
             (equal (unicode::regular-expression-group-indices regex)
                    (unicode::regular-expression-group-indices sub))))
  :enable (regex-repetition-translation
           unicode::regular-expression-star
           unicode::regular-expression-lazy-star
           unicode::regular-expression-optional
           unicode::regular-expression-lazy-optional))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regex-translation-theorems
  :parents (regex-translation)
  :short "Theorems about the translation of patterns."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first two theorems are about the numbers of the capture groups.
     When a pattern has a translation,
     the number of the next group after the pattern
     is the number before it
     plus the number of capture groups of the pattern
     (see @(tsee regex-pattern-capture-count)),
     and the groups of the regular expression,
     in the order in which
     @(tsee unicode::regular-expression-group-indices) lists them,
     which is that of their opening parentheses,
     have the numbers from the first to the last, each once
     (see @(tsee regex-capture-numbers)).
     So the groups of the regular expression of a whole pattern
     have the numbers from 1 to the number of capture groups:
     this is the theorem
     @('group-indices-of-regex-pattern-regular-expression').")
   (xdoc::p
    "The theorem @('regex-pattern-translation-flags-when-group')
     says that a group, with a capture or without one,
     returns the flags that it was given,
     whatever changes of flags are inside it."))

  (defthm-regex-pattern-translation-flag
    (defthm regex-pattern-translation-groups
      (b* (((mv erp regex & new-index)
            (regex-pattern-translation pattern flags index ver))
           (count (regex-pattern-capture-count pattern)))
        (implies (not erp)
                 (and (equal new-index
                             (+ (nfix index) count))
                      (equal (unicode::regular-expression-group-indices
                              regex)
                             (regex-capture-numbers index count)))))
      :flag regex-pattern-translation)
    (defthm regex-pattern-list-translation-groups
      (b* (((mv erp regex & new-index)
            (regex-pattern-list-translation patterns alternation
                                            flags index ver))
           (count (regex-pattern-list-capture-count patterns)))
        (implies (not erp)
                 (and (equal new-index
                             (+ (nfix index) count))
                      (equal (unicode::regular-expression-group-indices
                              regex)
                             (regex-capture-numbers index count)))))
      :flag regex-pattern-list-translation)
    :hints (("Goal"
             :in-theory (enable fix)
             :expand ((regex-pattern-translation pattern flags index ver)
                      (:free (alternation)
                             (regex-pattern-list-translation
                              patterns alternation flags index ver))
                      (regex-pattern-capture-count pattern)
                      (regex-pattern-list-capture-count patterns)
                      (:free (first) (regex-capture-numbers first 0))
                      (:free (first count)
                             (regex-capture-numbers first (+ 1 count)))))))

  (defrule group-indices-of-regex-pattern-regular-expression
    (b* (((mv erp regex)
          (regex-pattern-regular-expression pattern flags ver)))
      (implies (not erp)
               (equal (unicode::regular-expression-group-indices regex)
                      (regex-capture-numbers
                       1 (regex-pattern-capture-count pattern)))))
    :enable regex-pattern-regular-expression)

  (defrule regex-pattern-translation-flags-when-group
    (implies (member-equal (regex-pattern-kind pattern)
                           '(:capture :named-capture :group))
             (equal (mv-nth 2 (regex-pattern-translation pattern
                                                         flags
                                                         index
                                                         ver))
                    (regex-flags-fix flags)))
    :expand (regex-pattern-translation pattern flags index ver)))
