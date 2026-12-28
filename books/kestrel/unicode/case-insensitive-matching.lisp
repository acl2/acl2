; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "regular-expressions")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ case-insensitive-matching
  :parents (regular-expressions)
  :short "Matching of regular expressions without regard to case
          [UTS #18, Section 1.5]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18, RL1.5] asks that an engine
     that can match without regard to case
     do it at least with the simple case folding:
     two code points match
     when they have the same @('Simple_Case_Folding')
     (see @(see simple-loose-matches)).")
   (xdoc::p
    "Here a regular expression is matched without regard to case
     by matching another regular expression in the usual way:
     @(tsee regular-expression-case-insensitive) puts,
     in place of each list of ranges and of each property
     of each character class, compatibility properties included,
     its closure under case.
     So a class that lists the letter k
     has the code points U+006B, U+004B and U+212A KELVIN SIGN,
     and the complement of that class has none of the three:
     the closure is taken before the operations on the classes.")
   (xdoc::p
    "The theorems say what this does.
     A character class in which every list of ranges and every property
     is under a closure does not tell apart
     two code points that match without regard to case
     (@('character-class-contains-p-when-case-closed-and-equivalent')).
     A regular expression with such classes does not tell apart
     two texts that match without regard to case:
     it matches the same stretches of both
     (@('regular-expression-match-p-when-case-closed-and-loose-match')).
     And a literal string that is matched without regard to case
     matches the strings that have the same simple case folding
     (@('regular-expression-match-p-of-case-insensitive-literal')),
     which is the default caseless matching of strings
     with the simple case folding [UTS #18, Section 1.5]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define character-class-case-insensitive ((class character-class-p))
  :returns (new-class character-class-p)
  :short "The character class that a class stands for
          when matching is without regard to case."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each list of ranges, each property
     and each compatibility property of the class
     is put under a closure under case;
     the operations on the classes stay.
     A closure that is already in the class stays as it is."))
  (character-class-case
   class
   :range-list (character-class-case-closure class)
   :property (character-class-case-closure class)
   :property-value (character-class-case-closure class)
   :property-string (character-class-case-closure class)
   :compatibility (character-class-case-closure class)
   :complement (character-class-complement
                (character-class-case-insensitive class.class))
   :union (character-class-union
           (character-class-case-insensitive class.left)
           (character-class-case-insensitive class.right))
   :intersection (character-class-intersection
                  (character-class-case-insensitive class.left)
                  (character-class-case-insensitive class.right))
   :difference (character-class-difference
                (character-class-case-insensitive class.left)
                (character-class-case-insensitive class.right))
   :symmetric-difference (character-class-symmetric-difference
                          (character-class-case-insensitive class.left)
                          (character-class-case-insensitive class.right))
   :case-closure (character-class-fix class))
  :measure (character-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define character-class-case-closed-p ((class character-class-p))
  :returns (yes/no booleanp)
  :short "Check that every list of ranges and every property
          of a character class is under a closure under case."
  :long
  (xdoc::topstring
   (xdoc::p
    "Then the class does not tell apart two code points
     that match without regard to case:
     see the theorem
     @('character-class-contains-p-when-case-closed-and-equivalent').
     The classes of @(tsee character-class-case-insensitive)
     are of this form."))
  (character-class-case
   class
   :range-list nil
   :property nil
   :property-value nil
   :property-string nil
   :compatibility nil
   :complement (character-class-case-closed-p class.class)
   :union (and (character-class-case-closed-p class.left)
               (character-class-case-closed-p class.right))
   :intersection (and (character-class-case-closed-p class.left)
                      (character-class-case-closed-p class.right))
   :difference (and (character-class-case-closed-p class.left)
                    (character-class-case-closed-p class.right))
   :symmetric-difference (and (character-class-case-closed-p class.left)
                              (character-class-case-closed-p class.right))
   :case-closure t)
  :measure (character-class-count class)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defrule character-class-case-closed-p-of-character-class-case-insensitive
    (character-class-case-closed-p (character-class-case-insensitive class))
    :induct (character-class-case-insensitive class)
    :enable character-class-case-insensitive)

  (defruled character-class-contains-p-when-case-closed-and-equivalent
    (implies (and (character-class-case-closed-p class)
                  (simple-case-equivalent-p cp1 cp2 ver))
             (equal (character-class-contains-p class cp1 ver)
                    (character-class-contains-p class cp2 ver)))
    :induct (character-class-case-closed-p class)
    :enable (character-class-contains-p
             simple-case-match-in-ranges-p
             simple-case-equivalents-when-simple-case-equivalent-p)
    :expand ((character-class-ranges class ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regular-expression-case-insensitive ((regex regular-expression-p))
  :returns (new-regex regular-expression-p)
  :short "The regular expression that a regular expression stands for
          when matching is without regard to case."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each character class is replaced
     (see @(tsee character-class-case-insensitive)):
     those that match a code point,
     and those of the tests of the code point before a position
     and of the code point at a position."))
  (regular-expression-case
   regex
   :empty (regular-expression-empty)
   :class (regular-expression-class
           (character-class-case-insensitive regex.class))
   :concat (regular-expression-concat
            (regular-expression-case-insensitive regex.left)
            (regular-expression-case-insensitive regex.right))
   :alt (regular-expression-alt
         (regular-expression-case-insensitive regex.left)
         (regular-expression-case-insensitive regex.right))
   :plus (regular-expression-plus
          (regular-expression-case-insensitive regex.sub)
          regex.greedy)
   :repeat (regular-expression-repeat
            (regular-expression-case-insensitive regex.sub)
            regex.min
            regex.max
            regex.greedy)
   :group (regular-expression-group
           regex.index
           (regular-expression-case-insensitive regex.sub))
   :start-of-text (regular-expression-start-of-text)
   :end-of-text (regular-expression-end-of-text)
   :preceded-by (regular-expression-preceded-by
                 (character-class-case-insensitive regex.class))
   :followed-by (regular-expression-followed-by
                 (character-class-case-insensitive regex.class)))
  :measure (regular-expression-count regex)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards :after-returns
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-case-closed-p ((regex regular-expression-p))
  :returns (yes/no booleanp)
  :short "Check that every character class of a regular expression
          has its lists of ranges and its properties
          under closures under case."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee character-class-case-closed-p).
     Then the regular expression does not tell apart two texts
     that match without regard to case:
     see @(see regular-expression-case-closed-theorems).
     The regular expressions of
     @(tsee regular-expression-case-insensitive) are of this form."))
  (regular-expression-case
   regex
   :empty t
   :class (character-class-case-closed-p regex.class)
   :concat (and (regular-expression-case-closed-p regex.left)
                (regular-expression-case-closed-p regex.right))
   :alt (and (regular-expression-case-closed-p regex.left)
             (regular-expression-case-closed-p regex.right))
   :plus (regular-expression-case-closed-p regex.sub)
   :repeat (regular-expression-case-closed-p regex.sub)
   :group (regular-expression-case-closed-p regex.sub)
   :start-of-text t
   :end-of-text t
   :preceded-by (character-class-case-closed-p regex.class)
   :followed-by (character-class-case-closed-p regex.class))
  :measure (regular-expression-count regex)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defrule
    regular-expression-case-closed-p-of-regular-expression-case-insensitive
    (regular-expression-case-closed-p
     (regular-expression-case-insensitive regex))
    :induct (regular-expression-case-insensitive regex)
    :enable regular-expression-case-insensitive))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Two texts that match without regard to case
; have code points that match at each position.

(local
 (defun nth-and-nth-induction (i x y)
   (if (zp i)
       (list x y)
     (nth-and-nth-induction (- i 1) (cdr x) (cdr y)))))

(defrulel simple-case-equivalent-p-of-nth-and-nth
  (implies (simple-loose-match-p x y ver)
           (simple-case-equivalent-p (nth i x) (nth i y) ver))
  :induct (nth-and-nth-induction i x y)
  :enable (nth simple-loose-match-p simple-case-equivalent-p)
  :expand ((to-simple-casefold x ver)
           (to-simple-casefold y ver)))

(defrulel character-class-contains-p-of-nth-when-simple-loose-match-p
  (implies (and (simple-loose-match-p cps cps2 ver)
                (character-class-case-closed-p class))
           (equal (character-class-contains-p class (nth i cps) ver)
                  (character-class-contains-p class (nth i cps2) ver)))
  :use (:instance character-class-contains-p-when-case-closed-and-equivalent
                  (cp1 (nth i cps))
                  (cp2 (nth i cps2))))

;;;;;;;;;;;;;;;;;;;;

; The regular expression that a repetition with numbers stands for
; has the classes of what is repeated.

(defrulel regular-expression-case-closed-p-of-regular-expression-concat
  (equal (regular-expression-case-closed-p
          (regular-expression-concat left right))
         (and (regular-expression-case-closed-p left)
              (regular-expression-case-closed-p right)))
  :expand ((regular-expression-case-closed-p
            (regular-expression-concat left right))))

(defrulel regular-expression-case-closed-p-of-regular-expression-alt
  (equal (regular-expression-case-closed-p
          (regular-expression-alt left right))
         (and (regular-expression-case-closed-p left)
              (regular-expression-case-closed-p right)))
  :expand ((regular-expression-case-closed-p
            (regular-expression-alt left right))))

(defrulel regular-expression-case-closed-p-of-regular-expression-plus
  (equal (regular-expression-case-closed-p
          (regular-expression-plus sub greedy))
         (regular-expression-case-closed-p sub))
  :expand ((regular-expression-case-closed-p
            (regular-expression-plus sub greedy))))

(defrulel regular-expression-case-closed-p-of-repeat-exactly
  (implies (regular-expression-case-closed-p regex)
           (regular-expression-case-closed-p
            (regular-expression-repeat-exactly regex n)))
  :induct (regular-expression-repeat-exactly regex n)
  :enable regular-expression-repeat-exactly)

(defrulel regular-expression-case-closed-p-of-repeat-at-most
  (implies (regular-expression-case-closed-p regex)
           (regular-expression-case-closed-p
            (regular-expression-repeat-at-most regex n greedy)))
  :induct (regular-expression-repeat-at-most regex n greedy)
  :enable (regular-expression-repeat-at-most
           regular-expression-optional
           regular-expression-lazy-optional))

(defrulel regular-expression-case-closed-p-of-repeat-expansion
  (implies (and (regular-expression-case regex :repeat)
                (regular-expression-case-closed-p regex))
           (regular-expression-case-closed-p
            (regular-expression-repeat-expansion regex)))
  :expand ((regular-expression-case-closed-p regex))
  :enable (regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-repeat-at-least
           regular-expression-star
           regular-expression-lazy-star))

(defthm-regular-expression-match-p-flag
  (defthm regular-expression-match-p-when-case-closed-lemma
    (implies (and (regular-expression-case-closed-p regex)
                  (simple-loose-match-p cps cps2 ver)
                  (natp start)
                  (natp end))
             (equal (regular-expression-match-p regex cps start end ver)
                    (regular-expression-match-p regex cps2 start end ver)))
    :rule-classes nil
    :flag regular-expression-match-p)
  (defthm regular-expression-match-concat-p-when-case-closed-lemma
    (implies (and (regular-expression-case-closed-p regex)
                  (simple-loose-match-p cps cps2 ver)
                  (natp start)
                  (natp mid)
                  (natp end)
                  (regular-expression-case regex :concat))
             (equal (regular-expression-match-concat-p regex cps start mid end
                                                       ver)
                    (regular-expression-match-concat-p regex cps2 start mid
                                                       end ver)))
    :rule-classes nil
    :flag regular-expression-match-concat-p)
  (defthm regular-expression-match-plus-p-when-case-closed-lemma
    (implies (and (regular-expression-case-closed-p regex)
                  (simple-loose-match-p cps cps2 ver)
                  (natp start)
                  (natp mid)
                  (natp end)
                  (regular-expression-case regex :plus))
             (equal (regular-expression-match-plus-p regex cps start mid end
                                                     ver)
                    (regular-expression-match-plus-p regex cps2 start mid end
                                                     ver)))
    :rule-classes nil
    :flag regular-expression-match-plus-p)
  :hints (("Goal"
           :in-theory (e/d (len-when-simple-loose-match-p nfix)
                           (simple-loose-match-p-symmetric))
           :expand ((regular-expression-case-closed-p regex)
                    (regular-expression-match-p regex cps start end ver)
                    (regular-expression-match-p regex cps2 start end ver)
                    (regular-expression-match-concat-p regex cps start mid end
                                                       ver)
                    (regular-expression-match-concat-p regex cps2 start mid
                                                       end ver)
                    (regular-expression-match-plus-p regex cps start mid end
                                                     ver)
                    (regular-expression-match-plus-p regex cps2 start mid end
                                                     ver)
                    (regular-expression-match-p regex cps start start
                                                ver)
                    (regular-expression-match-p regex cps end end
                                                ver)
                    (regular-expression-match-p regex cps 0 0
                                                ver)
                    (regular-expression-match-p regex cps (len cps2) (len cps2)
                                                ver)
                    (regular-expression-match-p regex cps start (+ 1 start)
                                                ver)
                    (regular-expression-match-p regex cps2 start start
                                                ver)
                    (regular-expression-match-p regex cps2 end end
                                                ver)
                    (regular-expression-match-p regex cps2 0 0
                                                ver)
                    (regular-expression-match-p regex cps2 (len cps2) (len cps2)
                                                ver)
                    (regular-expression-match-p regex cps2 start (+ 1 start)
                                                ver)
                    (regular-expression-match-concat-p regex cps start end end
                                                       ver)
                    (regular-expression-match-concat-p regex cps2 start end
                                                       end ver)
                    (regular-expression-match-plus-p regex cps start end end
                                                     ver)
                    (regular-expression-match-plus-p regex cps2 start end end
                                                     ver)
                    (regular-expression-match-plus-p regex cps mid mid end
                                                     ver)
                    (regular-expression-match-plus-p regex cps2 mid mid end
                                                     ver)
                    (regular-expression-match-plus-p regex cps start start
                                                     end ver)
                    (regular-expression-match-plus-p regex cps2 start start
                                                     end ver)
                    (regular-expression-match-plus-p regex cps end end end
                                                     ver)
                    (regular-expression-match-plus-p regex cps2 end end end
                                                     ver)))))

;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-case-closed-theorems
  :short "A regular expression whose classes are closed under case
          matches the same stretches of two texts
          that match without regard to case."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two texts have the same simple case folding
     (see @(tsee simple-loose-match-p)),
     and the regular expression is of the form
     of @(tsee regular-expression-case-closed-p).
     The second theorem is the first
     for the regular expressions of
     @(tsee regular-expression-case-insensitive)."))

  (defruled regular-expression-match-p-when-case-closed-and-loose-match
    (implies (and (regular-expression-case-closed-p regex)
                  (simple-loose-match-p cps cps2 ver))
             (equal (regular-expression-match-p regex cps start end ver)
                    (regular-expression-match-p regex cps2 start end ver)))
    :use (:instance regular-expression-match-p-when-case-closed-lemma
                    (start (nfix start))
                    (end (nfix end))))

  (defruled
    regular-expression-match-p-of-case-insensitive-when-loose-match
    (implies (simple-loose-match-p cps cps2 ver)
             (equal (regular-expression-match-p
                     (regular-expression-case-insensitive regex)
                     cps start end ver)
                    (regular-expression-match-p
                     (regular-expression-case-insensitive regex)
                     cps2 start end ver)))
    :use (:instance regular-expression-match-p-when-case-closed-lemma
                    (regex (regular-expression-case-insensitive regex))
                    (start (nfix start))
                    (end (nfix end)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel some-code-point-in-ranges-p-of-one-code-point
  (implies (code-point-listp cps)
           (equal (some-code-point-in-ranges-p cps (list (range c c)))
                  (and (member-equal (code-point-fix c) cps)
                       t)))
  :induct (len cps)
  :enable (some-code-point-in-ranges-p
           member-equal
           len
           code-point-in-ranges-p
           code-point-in-range-p))

(defrulel some-code-point-in-ranges-p-of-ranges-normalize
  (equal (some-code-point-in-ranges-p cps (ranges-normalize ranges))
         (some-code-point-in-ranges-p cps ranges))
  :induct (len cps)
  :enable (some-code-point-in-ranges-p len))

(defrule character-class-contains-p-of-case-insensitive-code-point
  :parents (character-class-case-insensitive)
  :short "A class of one code point, without regard to case,
          has the code points that match that code point."
  (equal (character-class-contains-p
          (character-class-case-insensitive
           (character-class-of-code-point c))
          cp
          ver)
         (simple-case-equivalent-p c cp ver))
  :enable (character-class-case-insensitive
           character-class-of-code-point
           simple-case-match-in-ranges-p))

;;;;;;;;;;;;;;;;;;;;

; The proof for a literal is through the ends of its matches,
; as for REGULAR-EXPRESSION-MATCH-P-OF-REGULAR-EXPRESSION-LITERAL.

(local
 (define loose-prefix-p ((literal code-point-listp)
                         (tail code-point-listp)
                         (ver versionp))
   :returns (yes/no booleanp)
   (or (endp literal)
       (and (consp tail)
            (simple-case-equivalent-p (car literal) (car tail) ver)
            (loose-prefix-p (cdr literal) (cdr tail) ver)))
   :hooks nil))

(local
 (defun literal-induction (literal start)
   (if (endp literal)
       (list start)
     (literal-induction (cdr literal) (+ 1 (nfix start))))))

(defruledl nthcdr-of-1+-nfix
  (equal (nthcdr (+ 1 (nfix i)) x)
         (cdr (nthcdr i x)))
  :enable (nfix fix natp)
  :expand ((nthcdr (+ 1 i) x)
           (nthcdr 1 x)
           (nthcdr i x)))

(defruledl nfix-of-1+-nfix
  (equal (nfix (+ 1 (nfix i)))
         (+ 1 (nfix i)))
  :enable nfix)

(defrulel regular-expression-match-ends-of-case-insensitive-literal
  (implies (<= (nfix start) (len cps))
           (equal (regular-expression-match-ends
                   (regular-expression-case-insensitive
                    (regular-expression-literal literal))
                   cps start ver)
                  (if (loose-prefix-p literal (nthcdr start cps) ver)
                      (list (+ (nfix start) (len literal)))
                    nil)))
  :induct (literal-induction literal start)
  :enable (regular-expression-literal
           regular-expression-case-insensitive
           loose-prefix-p
           nthcdr-of-1+-nfix
           nfix-of-1+-nfix
           len
           fix)
  :disable member-equal-of-regular-expression-match-ends)

(defrulel loose-prefix-p-in-terms-of-take
  (equal (loose-prefix-p literal tail ver)
         (and (<= (len literal) (len tail))
              (simple-loose-match-p literal
                                    (take (len literal) tail)
                                    ver)))
  :induct (loose-prefix-p literal tail ver)
  :enable (loose-prefix-p
           simple-loose-match-p
           simple-case-equivalent-p
           to-simple-casefold
           len
           take
           fix)
  :expand ((take (+ 1 (len (cdr literal))) tail)))

(defrule regular-expression-match-p-of-case-insensitive-literal
  :parents (regular-expression-case-insensitive)
  :short "A literal that is matched without regard to case
          matches the stretches of a text
          that have the same simple case folding as its string."
  (equal (regular-expression-match-p
          (regular-expression-case-insensitive
           (regular-expression-literal literal))
          cps start end ver)
         (and (equal (nfix end) (+ (nfix start) (len literal)))
              (<= (nfix end) (len cps))
              (simple-loose-match-p literal
                                    (take (len literal) (nthcdr start cps))
                                    ver)))
  :cases ((<= (nfix start) (len cps)))
  :use (:instance bounds-when-regular-expression-match-p
                  (regex (regular-expression-case-insensitive
                          (regular-expression-literal literal))))
  :enable (regular-expression-match-p-in-terms-of-match-ends
           nfix
           fix)
  :disable member-equal-of-regular-expression-match-ends)
