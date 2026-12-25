; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "character-classes")
(include-book "line-boundaries")
(include-book "std/basic/two-nats-measure" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regular-expressions
  :parents (unicode)
  :short "Regular expressions over code points, and what they match
          [UTS #18]."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #18], Unicode Regular Expressions,
     says what a regular expression engine does to support Unicode.
     Its Level 1 is about code points as the units of matching
     [UTS #18, RL1.7], character classes given by properties
     and by operations on sets [UTS #18, RL1.2 and RL1.3],
     word boundaries [UTS #18, RL1.4],
     matching without regard to case [UTS #18, RL1.5]
     and line boundaries [UTS #18, RL1.6].
     It takes the regular expressions themselves as known:
     concatenation, alternatives and repetition are its notation
     [UTS #18, Section 0.1], and it gives no syntax for them
     that an engine must have.")
   (xdoc::p
    "Here @(tsee regular-expression) is an abstract syntax
     of regular expressions over code points,
     with the character classes of @(see character-classes),
     and @(tsee regular-expression-match-p) says
     which stretches of a text a regular expression matches.
     Both are definitions of this library.
     A regular expression matches a stretch of a text,
     from a position to a position,
     and not a string by itself,
     because some regular expressions look at the text around the match:
     at the start or the end of the text,
     or at the code point before or after a position.
     The word boundaries and the line boundaries are made of these
     (see @(see regular-expression-boundaries)).")
   (xdoc::p
    "@(tsee regular-expression-match-ends) computes
     the ends of the matches that start at a position,
     in the order in which a backtracking matcher finds them,
     and @(tsee regular-expression-search) finds
     the first match in a text.
     The theorems of @(see regular-expression-match-theorems)
     say that these agree with @(tsee regular-expression-match-p).
     Matching without regard to case
     is in @(see case-insensitive-matching).")
   (xdoc::p
    "Not all of this is from [UTS #18].
     The character classes and the properties in them,
     the boundaries of words and of lines,
     and the matching without regard to case formalize it.
     The regular expressions themselves and the stretches that they match
     are what it takes as given; they are defined here in the usual way.
     The order of the matches and the groups with their captures
     are not from a specification: [UTS #18] does not address them
     (see @(see regular-expression-match-order),
     @(see regular-expression-captures)
     and @(see unspecified-behavior)).
     The line boundaries of engines with fewer line terminators
     are not what [UTS #18] asks for
     (see @(see regular-expression-line-variants)
     and @(see nonconforming-behavior)).
     These are kept apart from the rest.")
   (xdoc::p
    "The abstract syntax has groups whose matches are kept
     (see @(see regular-expression-captures))
     and no references to them.
     Its repetitions are @('X+'), greedy or lazy,
     and the repetition with numbers, such as @('X{2,5}'),
     which also writes @('X*') and @('X?').
     A repetition with numbers stands for a regular expression
     that is made of @('X+'), of the choice and of the concatenation
     (see @(see regular-expression-repetitions));
     an order of the matches can have a rule of its own for it
     (see @(see regular-expression-match-orders)).")
   (xdoc::p
    "The regular expressions of the grapheme clusters
     (see @(see grapheme-cluster-regular-expressions))
     are a separate, smaller model,
     whose sets are those of [UAX #29, Table 1c]."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(encapsulate ()

  ;; The proofs of the type need induction,
  ;; and the fixing function of the natural numbers.
  (local (set-induction-depth-limit 1))
  (local (in-theory (enable nfix natp)))

  (fty::deftypes regular-expression-types
    (fty::deftagsum regular-expression
      :short "Fixtype of regular expressions over code points."
      :long
      (xdoc::topstring
       (xdoc::p
        "A regular expression is one of the following.
         The empty regular expression (@(':empty')),
         which matches the empty stretch at each position.
         A character class (@(':class')),
         which matches one code point of the class.
         A concatenation @('X Y') (@(':concat')),
         a choice @('X | Y') between two alternatives (@(':alt')),
         and a repetition @('X+'), one or more times (@(':plus')),
         which is greedy or lazy:
         the two match the same stretches,
         and a matcher tries more repetitions first for the greedy one
         and fewer first for the lazy one, which is written @('X+?')
         (see @(tsee regular-expression-match-ends)).
         A repetition with numbers (@(':repeat')),
         which has a least number of repetitions,
         a greatest number or none, and is greedy or lazy:
         @('X{2,5}'), @('X{2,}'), and also @('X*') and @('X?'),
         whose numbers are 0 and none, and 0 and 1.
         It matches what the regular expression matches
         that @(tsee regular-expression-repeat-expansion) makes of it
         with copies of @('X'), choices and @('X+').
         A group (@(':group')), which is a regular expression
         with a number, and matches what that regular expression matches;
         a matcher can keep the stretch that each group matched
         (see @(see regular-expression-captures)).
         The start of the text (@(':start-of-text'))
         and the end of the text (@(':end-of-text')),
         which match the empty stretch at that position only.
         A test of the code point before the position
         (@(':preceded-by')) or of the code point at the position
         (@(':followed-by')), which matches the empty stretch
         at a position where that code point is there
         and is in a character class.
         See @(tsee regular-expression-match-p)."))
      (:empty ())
      (:class ((class character-class)))
      (:concat ((left regular-expression) (right regular-expression)))
      (:alt ((left regular-expression) (right regular-expression)))
      (:plus ((sub regular-expression) (greedy bool)))
      (:repeat ((sub regular-expression)
                (min nat)
                (max acl2::maybe-natp)
                (greedy bool)))
      (:group ((index nat) (sub regular-expression)))
      (:start-of-text ())
      (:end-of-text ())
      (:preceded-by ((class character-class)))
      (:followed-by ((class character-class)))
      :pred regular-expression-p)))

;;;;;;;;;;;;;;;;;;;;

(defmacro regular-expression-concat* (x y &rest more)
  ;; The concatenation of two or more regular expressions.
  (if (consp more)
      `(regular-expression-concat ,x (regular-expression-concat* ,y ,@more))
    `(regular-expression-concat ,x ,y)))

(defmacro regular-expression-alt* (x y &rest more)
  ;; The choice between two or more alternatives, in order.
  (if (consp more)
      `(regular-expression-alt ,x (regular-expression-alt* ,y ,@more))
    `(regular-expression-alt ,x ,y)))

(defxdoc regular-expression-repetitions
  :parents (regular-expressions)
  :short "The repetitions of regular expressions
          that are made of @('X+'), of the choice and of the concatenation."
  :long
  (xdoc::topstring
   (xdoc::p
    "A regular expression engine has @('X*') and @('X?'),
     the repetitions with numbers @('X{n}'), @('X{n,}') and @('X{n,m}'),
     and a lazy form of each, which is written with one more @('?').
     Here each is a regular expression that is made
     of the repetition @('X+'), greedy or lazy,
     of the choice with the empty regular expression,
     and of the concatenation.
     The order of the two alternatives of a choice
     and the kind of the @('X+') say which matches a matcher tries first
     (see @(tsee regular-expression-match-ends)):
     that order is part of what these definitions say.
     See @(see unicode-coverage), under the programming languages,
     for an implementation that builds these repetitions in this way.")
   (xdoc::p
    "The abstract syntax also has the repetition with numbers
     as a form of its own (@(':repeat')),
     with a least number, a greatest number or none,
     and the kind, greedy or lazy.
     @(tsee regular-expression-repeat-expansion) gives
     the regular expression of this topic that it stands for.
     That is what it means for @(tsee regular-expression-match-p),
     for the order of @(tsee regular-expression-match-ends)
     and for the captures;
     one of the orders of @(see regular-expression-match-orders)
     has a rule of its own for it,
     and the theorem that this order lists the matches
     says that the rule and the regular expression of this topic agree
     on the stretches that are matched.")))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-star ((regex regular-expression-p))
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X*'), which is the choice
          between the greedy @('X+') and the empty regular expression."
  (regular-expression-alt (regular-expression-plus regex t)
                          (regular-expression-empty))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-lazy-star ((regex regular-expression-p))
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X*?'), which is the choice
          between the empty regular expression and the lazy @('X+?')."
  (regular-expression-alt (regular-expression-empty)
                          (regular-expression-plus regex nil))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-optional ((regex regular-expression-p))
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X?'),
          which is the choice between @('X')
          and the empty regular expression."
  (regular-expression-alt regex (regular-expression-empty))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-lazy-optional ((regex regular-expression-p))
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X??'),
          which is the choice between the empty regular expression
          and @('X')."
  (regular-expression-alt (regular-expression-empty) regex)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-exactly ((regex regular-expression-p)
                                           (n natp))
  :returns (new-regex regular-expression-p
                      :hints
                      (("Goal"
                        :induct (regular-expression-repeat-exactly regex n)
                        :in-theory
                        (enable regular-expression-repeat-exactly))))
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X{n}'):
          @('X'), a number of times in a row."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the concatenation of that many @('X')
     and of the empty regular expression."))
  (if (zp n)
      (regular-expression-empty)
    (regular-expression-concat
     regex
     (regular-expression-repeat-exactly regex (- n 1))))
  :verify-guards :after-returns
  :hooks nil

  ///

  (fty::deffixequiv regular-expression-repeat-exactly
    :hints (("Goal"
             :induct (regular-expression-repeat-exactly regex n)
             :in-theory (enable regular-expression-repeat-exactly nfix)
             :expand ((regular-expression-repeat-exactly
                       (regular-expression-fix regex)
                       n)
                      (regular-expression-repeat-exactly regex (nfix n))
                      (regular-expression-repeat-exactly regex 0))))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-at-least ((regex regular-expression-p)
                                            (n natp)
                                            (greedy booleanp))
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X{n,}'), or @('X{n,}?') if lazy:
          @('X'), a number of times or more in a row."
  :long
  (xdoc::topstring
   (xdoc::p
    "For the number 0 it is @('X*'), or @('X*?').
     For another number it is one fewer @('X') in a row
     (see @(tsee regular-expression-repeat-exactly))
     and then @('X+'), or @('X+?')."))
  (b* ((greedy (and greedy t)))
    (cond ((zp n) (if greedy
                      (regular-expression-star regex)
                    (regular-expression-lazy-star regex)))
          (t (regular-expression-concat
              (regular-expression-repeat-exactly regex (- n 1))
              (regular-expression-plus regex greedy)))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-at-most ((regex regular-expression-p)
                                           (n natp)
                                           (greedy booleanp))
  :returns (new-regex regular-expression-p
                      :hints
                      (("Goal"
                        :induct
                        (regular-expression-repeat-at-most regex n greedy)
                        :in-theory
                        (enable regular-expression-repeat-at-most))))
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X{0,n}'), or @('X{0,n}?') if lazy:
          @('X'), at most a number of times in a row."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is made of optional parts, one inside the other:
     for the number 3 it is @('(X(X(X)?)?)?'),
     and with @('??') in place of each @('?') if lazy.
     For the number 0 it is the empty regular expression."))
  (b* (((when (zp n)) (regular-expression-empty))
       (more (regular-expression-concat
              regex
              (regular-expression-repeat-at-most regex (- n 1) greedy))))
    (if greedy
        (regular-expression-optional more)
      (regular-expression-lazy-optional more)))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-between ((regex regular-expression-p)
                                           (min natp)
                                           (max natp)
                                           (greedy booleanp))
  :guard (<= min max)
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression @('X{min,max}'),
          or @('X{min,max}?') if lazy:
          @('X'), between two numbers of times in a row."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the first number of @('X') in a row
     (see @(tsee regular-expression-repeat-exactly))
     and then at most as many more as the difference of the two numbers
     (see @(tsee regular-expression-repeat-at-most))."))
  (regular-expression-concat
   (regular-expression-repeat-exactly regex min)
   (regular-expression-repeat-at-most regex
                                      (nfix (- (nfix max) (nfix min)))
                                      greedy))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-expansion ((regex regular-expression-p))
  :guard (regular-expression-case regex :repeat)
  :returns (new-regex regular-expression-p)
  :parents (regular-expression-repetitions)
  :short "The regular expression that a repetition with numbers stands for,
          which is made of copies, of choices and of @('X+')."
  :long
  (xdoc::topstring
   (xdoc::p
    "With a greatest number it is
     @(tsee regular-expression-repeat-between),
     and without one it is @(tsee regular-expression-repeat-at-least).
     A least number above the greatest counts as the greatest.")
   (xdoc::p
    "The relation @(tsee regular-expression-match-p),
     the captures of the groups
     and the orders of the matches that have no rule of their own
     for the repetition with numbers
     take that repetition as this regular expression
     (see @(see regular-expression-match-orders))."))
  (b* ((sub (regular-expression-repeat->sub regex))
       (min (regular-expression-repeat->min regex))
       (max (regular-expression-repeat->max regex))
       (greedy (regular-expression-repeat->greedy regex)))
    (if max
        (regular-expression-repeat-between sub
                                           (if (< min max) min max)
                                           max
                                           greedy)
      (regular-expression-repeat-at-least sub min greedy)))
  :guard-hints (("Goal" :in-theory (enable acl2::maybe-natp natp)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeat-depth ((regex regular-expression-p))
  :returns (depth natp :rule-classes (:rewrite :type-prescription))
  :parents (regular-expression-repetitions)
  :short "How many repetitions with numbers of a regular expression
          are one inside the other, at most."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is for the measures of the functions
     that take a repetition with numbers as the regular expression
     that it stands for (see @(tsee regular-expression-repeat-expansion)):
     that regular expression has more parts than the repetition,
     and its repetitions with numbers are less deep."))
  (regular-expression-case
   regex
   :concat (b* ((left (regular-expression-repeat-depth regex.left))
                (right (regular-expression-repeat-depth regex.right)))
             (if (< left right) right left))
   :alt (b* ((left (regular-expression-repeat-depth regex.left))
             (right (regular-expression-repeat-depth regex.right)))
          (if (< left right) right left))
   :plus (regular-expression-repeat-depth regex.sub)
   :repeat (+ 1 (regular-expression-repeat-depth regex.sub))
   :group (regular-expression-repeat-depth regex.sub)
   :otherwise 0)
  :measure (regular-expression-count regex)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

(defsection regular-expression-repeat-depth-theorems
  :parents (regular-expression-repeat-depth)
  :short "The depth of the parts of a regular expression,
          and of the regular expressions
          of @(see regular-expression-repetitions)."

  (defrule regular-expression-repeat-depth-of-regular-expression-concat
    (equal (regular-expression-repeat-depth
            (regular-expression-concat left right))
           (if (< (regular-expression-repeat-depth left)
                  (regular-expression-repeat-depth right))
               (regular-expression-repeat-depth right)
             (regular-expression-repeat-depth left)))
    :expand ((regular-expression-repeat-depth
              (regular-expression-concat left right))))

  (defrule regular-expression-repeat-depth-of-regular-expression-alt
    (equal (regular-expression-repeat-depth
            (regular-expression-alt left right))
           (if (< (regular-expression-repeat-depth left)
                  (regular-expression-repeat-depth right))
               (regular-expression-repeat-depth right)
             (regular-expression-repeat-depth left)))
    :expand ((regular-expression-repeat-depth
              (regular-expression-alt left right))))

  (defrule regular-expression-repeat-depth-of-regular-expression-plus
    (equal (regular-expression-repeat-depth
            (regular-expression-plus sub greedy))
           (regular-expression-repeat-depth sub))
    :expand ((regular-expression-repeat-depth
              (regular-expression-plus sub greedy))))

  (defrule regular-expression-repeat-depth-of-regular-expression-empty
    (equal (regular-expression-repeat-depth (regular-expression-empty))
           0))

  (defrule regular-expression-repeat-depth-of-concat->left
    (implies (regular-expression-case regex :concat)
             (<= (regular-expression-repeat-depth
                  (regular-expression-concat->left regex))
                 (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-concat->right
    (implies (regular-expression-case regex :concat)
             (<= (regular-expression-repeat-depth
                  (regular-expression-concat->right regex))
                 (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-alt->left
    (implies (regular-expression-case regex :alt)
             (<= (regular-expression-repeat-depth
                  (regular-expression-alt->left regex))
                 (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-alt->right
    (implies (regular-expression-case regex :alt)
             (<= (regular-expression-repeat-depth
                  (regular-expression-alt->right regex))
                 (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-plus->sub
    (implies (regular-expression-case regex :plus)
             (equal (regular-expression-repeat-depth
                     (regular-expression-plus->sub regex))
                    (regular-expression-repeat-depth regex)))
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-group->sub
    (implies (regular-expression-case regex :group)
             (equal (regular-expression-repeat-depth
                     (regular-expression-group->sub regex))
                    (regular-expression-repeat-depth regex)))
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-repeat->sub
    (implies (regular-expression-case regex :repeat)
             (< (regular-expression-repeat-depth
                 (regular-expression-repeat->sub regex))
                (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :expand ((regular-expression-repeat-depth regex)))

  (defrule regular-expression-repeat-depth-of-repeat-exactly
    (<= (regular-expression-repeat-depth
         (regular-expression-repeat-exactly regex n))
        (regular-expression-repeat-depth regex))
    :rule-classes :linear
    :induct (regular-expression-repeat-exactly regex n)
    :enable regular-expression-repeat-exactly)

  (defrule regular-expression-repeat-depth-of-repeat-at-most
    (<= (regular-expression-repeat-depth
         (regular-expression-repeat-at-most regex n greedy))
        (regular-expression-repeat-depth regex))
    :rule-classes :linear
    :induct (regular-expression-repeat-at-most regex n greedy)
    :enable (regular-expression-repeat-at-most
             regular-expression-optional
             regular-expression-lazy-optional))

  (defrule regular-expression-repeat-depth-of-repeat-between
    (<= (regular-expression-repeat-depth
         (regular-expression-repeat-between regex min max greedy))
        (regular-expression-repeat-depth regex))
    :rule-classes :linear
    :enable regular-expression-repeat-between)

  (defrule regular-expression-repeat-depth-of-repeat-at-least
    (<= (regular-expression-repeat-depth
         (regular-expression-repeat-at-least regex n greedy))
        (regular-expression-repeat-depth regex))
    :rule-classes :linear
    :enable (regular-expression-repeat-at-least
             regular-expression-star
             regular-expression-lazy-star))

  (defrule regular-expression-repeat-depth-of-repeat-expansion
    (implies (regular-expression-case regex :repeat)
             (< (regular-expression-repeat-depth
                 (regular-expression-repeat-expansion regex))
                (regular-expression-repeat-depth regex)))
    :rule-classes :linear
    :enable regular-expression-repeat-expansion))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defines regular-expression-match-p
  :short "Check if a regular expression matches a stretch of a text,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is a list of code points.
     The stretch has the code points from the position @('start')
     to the position before @('end'),
     where the position of a code point
     is the number of code points before it;
     @('start') is at most @('end'),
     which is at most the length of the text.
     The empty stretch at a position has no code point:
     its two positions are the same.")
   (xdoc::p
    "The empty regular expression matches each empty stretch.
     A character class matches a stretch of one code point,
     if the code point is in the class
     (see @(tsee character-class-contains-p)).
     @('X Y') matches a stretch
     if @('X') matches a first part of it and @('Y') the rest;
     either part may be empty.
     @('X | Y') matches what @('X') matches and what @('Y') matches.
     @('X+') matches what @('X') matches,
     and a stretch of which @('X') matches a first part that is not empty
     and @('X+') matches the rest.
     A repetition with numbers matches
     what the regular expression matches that it stands for
     (see @(tsee regular-expression-repeat-expansion)).
     The start of the text matches the empty stretch at the position 0,
     and the end of the text the one at the length of the text.
     A test of the code point before a position
     matches the empty stretch at a position that is not 0
     if the code point before it is in the class,
     and a test of the code point at a position
     matches the empty stretch at a position before the end
     if the code point there is in the class.")
   (xdoc::p
    "The version of Unicode is for the properties
     of the character classes."))

  (define regular-expression-match-p ((regex regular-expression-p)
                                      (cps code-point-listp)
                                      (start natp)
                                      (end natp)
                                      (ver versionp))
    :returns (yes/no booleanp)
    (b* ((start (lnfix start))
         (end (lnfix end))
         ((unless (and (<= start end)
                       (<= end (len cps))))
          nil))
      (regular-expression-case
       regex
       :empty (equal start end)
       :class (and (equal end (+ 1 start))
                   (character-class-contains-p regex.class
                                               (code-point-fix
                                                (nth start cps))
                                               ver))
       :concat (regular-expression-match-concat-p regex cps start start end
                                                  ver)
       :alt (or (regular-expression-match-p regex.left cps start end ver)
                (regular-expression-match-p regex.right cps start end ver))
       :plus (regular-expression-match-plus-p regex cps start start end ver)
       :repeat (regular-expression-match-p
                (regular-expression-repeat-expansion regex)
                cps start end ver)
       :group (regular-expression-match-p regex.sub cps start end ver)
       :start-of-text (and (equal start end)
                           (equal start 0))
       :end-of-text (and (equal start end)
                         (equal start (len cps)))
       :preceded-by (and (equal start end)
                         (< 0 start)
                         (character-class-contains-p regex.class
                                                     (code-point-fix
                                                      (nth (- start 1) cps))
                                                     ver))
       :followed-by (and (equal start end)
                         (< start (len cps))
                         (character-class-contains-p regex.class
                                                     (code-point-fix
                                                      (nth start cps))
                                                     ver))))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (nfix end) (nfix start)))
                    1
                    0)))

  (define regular-expression-match-concat-p ((regex regular-expression-p)
                                             (cps code-point-listp)
                                             (start natp)
                                             (mid natp)
                                             (end natp)
                                             (ver versionp))
    :guard (regular-expression-case regex :concat)
    :returns (yes/no booleanp)
    :parents nil
    ;; Check if, for some position from MID to END,
    ;; the left part of the concatenation REGEX matches from START to it
    ;; and the right part from it to END.
    (b* ((start (lnfix start))
         (mid (lnfix mid))
         (end (lnfix end))
         ((unless (and (regular-expression-case regex :concat)
                       (<= start mid)
                       (<= mid end)
                       (<= end (len cps))))
          nil))
      (or (and (regular-expression-match-p
                (regular-expression-concat->left regex)
                cps start mid ver)
               (regular-expression-match-p
                (regular-expression-concat->right regex)
                cps mid end ver))
          (and (< mid end)
               (regular-expression-match-concat-p regex cps start (+ 1 mid)
                                                  end ver))))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (nfix end) (nfix start)))
                    0
                    (nfix (- (nfix end) (nfix mid))))))

  (define regular-expression-match-plus-p ((regex regular-expression-p)
                                           (cps code-point-listp)
                                           (start natp)
                                           (mid natp)
                                           (end natp)
                                           (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (yes/no booleanp)
    :parents nil
    ;; Check if, for some position from MID to END,
    ;; what the repetition REGEX repeats matches from START to it,
    ;; and either it is END, or it is after START
    ;; and REGEX matches from it to END.
    (b* ((start (lnfix start))
         (mid (lnfix mid))
         (end (lnfix end))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start mid)
                       (<= mid end)
                       (<= end (len cps))))
          nil))
      (or (and (regular-expression-match-p
                (regular-expression-plus->sub regex)
                cps start mid ver)
               (or (equal mid end)
                   (and (< start mid)
                        (regular-expression-match-p regex cps mid end ver))))
          (and (< mid end)
               (regular-expression-match-plus-p regex cps start (+ 1 mid)
                                                end ver))))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (nfix end) (nfix start)))
                    0
                    (nfix (- (nfix end) (nfix mid))))))

  :hints (("Goal" :in-theory (enable nfix fix)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-match-p
    :hints (("Goal" :in-theory (enable natp nfix))))

  (fty::deffixequiv-mutual regular-expression-match-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel nat-listp-of-append
  (implies (and (nat-listp x)
                (nat-listp y))
           (nat-listp (append x y)))
  :induct (len x)
  :enable (append nat-listp len))

(defrulel nfix-of-len
  (equal (nfix (len x))
         (len x))
  :enable nfix)

(defines regular-expression-match-ends
  :short "The ends of the matches of a regular expression
          that start at a position of a text,
          in the order in which a backtracking matcher finds them,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The result has the positions @('end') for which
     the regular expression matches the stretch
     from @('start') to @('end')
     (see @(tsee regular-expression-match-p)
     and @(see regular-expression-match-theorems)).
     A position can be in the result more than once.")
   (xdoc::p
    "The order is that of a matcher that tries
     the first alternative of a choice before the second,
     and one more repetition before none.
     The ends for @('X | Y') are those for @('X'), then those for @('Y').
     The ends for @('X Y') are, for each end for @('X') in order,
     the ends for @('Y') from there, in order.
     The ends for @('X+') are, for each end for @('X') in order,
     that end itself if it is the start,
     and otherwise the ends of the further repetitions from there
     and then that end.
     The further repetitions are matches of @('X')
     none of which is the empty stretch:
     a match of @('X') that is the empty stretch ends the repetition
     if it is the first, and is passed over if it is a later one.
     For example, @('(|a)+') and @('(|a)*') prefer the empty stretch
     at the start of a text of the letter a,
     and @('(a|)+') prefers the longest stretch.
     This is the greedy repetition.
     For the lazy one, @('X+?'), each end comes
     before the ends of the further repetitions from it.
     The ends for a repetition with numbers are those
     for the regular expression that it stands for
     (see @(tsee regular-expression-repeat-expansion)).
     An empty match of what is repeated is where matchers differ:
     see @(tsee regular-expression-repetitions-nonempty-p),
     and @(see unicode-coverage), under the programming languages,
     for an implementation and how far it has this order.
     The function @(tsee regex-match-lengths),
     for the regular expressions of the grapheme clusters,
     has the same order."))

  (define regular-expression-match-ends ((regex regular-expression-p)
                                         (cps code-point-listp)
                                         (start natp)
                                         (ver versionp))
    :returns (ends nat-listp)
    (b* ((start (lnfix start))
         ((unless (<= start (len cps))) nil))
      (regular-expression-case
       regex
       :empty (list start)
       :class (if (and (< start (len cps))
                       (character-class-contains-p regex.class
                                                   (code-point-fix
                                                    (nth start cps))
                                                   ver))
                  (list (+ 1 start))
                nil)
       :concat (regular-expression-match-ends-after
                (regular-expression-match-ends regex.left cps start ver)
                regex.right
                cps
                ver)
       :alt (append (regular-expression-match-ends regex.left cps start ver)
                    (regular-expression-match-ends regex.right cps start ver))
       :plus (regular-expression-plus-match-ends-after
              (regular-expression-match-ends regex.sub cps start ver)
              regex
              cps
              start
              ver)
       :repeat (regular-expression-match-ends
                (regular-expression-repeat-expansion regex)
                cps start ver)
       :group (regular-expression-match-ends regex.sub cps start ver)
       :start-of-text (if (equal start 0)
                          (list start)
                        nil)
       :end-of-text (if (equal start (len cps))
                        (list start)
                      nil)
       :preceded-by (if (and (< 0 start)
                             (character-class-contains-p
                              regex.class
                              (code-point-fix (nth (- start 1) cps))
                              ver))
                        (list start)
                      nil)
       :followed-by (if (and (< start (len cps))
                             (character-class-contains-p
                              regex.class
                              (code-point-fix (nth start cps))
                              ver))
                        (list start)
                      nil)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    3
                    0)))

  (define regular-expression-match-ends-after ((mids nat-listp)
                                               (regex regular-expression-p)
                                               (cps code-point-listp)
                                               (ver versionp))
    :returns (ends nat-listp)
    :parents nil
    ;; The ends of the matches of REGEX that start at each position
    ;; in MIDS, in order.
    (b* (((when (endp mids)) nil)
         (mid (lnfix (car mids))))
      (append (regular-expression-match-ends regex cps mid ver)
              (regular-expression-match-ends-after (cdr mids) regex cps ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (+ 1 (len cps))
                    0
                    (len mids))))

  (define regular-expression-plus-match-ends-after
    ((mids nat-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (ends nat-listp)
    :parents nil
    ;; For each position in MIDS, in order: START, if the position is START;
    ;; and, if the position is after START,
    ;; the ends of the further repetitions of the repetition REGEX from it.
    (b* (((when (endp mids)) nil)
         (start (lnfix start))
         (mid (lnfix (car mids)))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start mid)
                       (<= mid (len cps))))
          (regular-expression-plus-match-ends-after (cdr mids) regex cps start
                                                    ver))
         ((when (equal mid start))
          (cons start
                (regular-expression-plus-match-ends-after (cdr mids) regex cps
                                                          start ver))))
      (append (regular-expression-loop-match-ends regex cps mid ver)
              (regular-expression-plus-match-ends-after (cdr mids) regex cps
                                                        start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    2
                    (len mids))))

  (define regular-expression-loop-match-ends ((regex regular-expression-p)
                                              (cps code-point-listp)
                                              (start natp)
                                              (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (ends nat-listp)
    :parents nil
    ;; The ends of the further repetitions of the repetition REGEX
    ;; from START: zero or more matches of what REGEX repeats,
    ;; one after the other, none of the empty stretch.
    ;; START itself, for no further match,
    ;; is last if REGEX is greedy and first if it is lazy.
    (b* ((start (lnfix start))
         ((unless (and (regular-expression-case regex :plus)
                       (<= start (len cps))))
          nil)
         (further (regular-expression-loop-match-ends-after
                   (regular-expression-match-ends
                    (regular-expression-plus->sub regex)
                    cps start ver)
                   regex
                   cps
                   start
                   ver)))
      (if (regular-expression-plus->greedy regex)
          (append further (list start))
        (cons start further)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    1
                    0)))

  (define regular-expression-loop-match-ends-after
    ((mids nat-listp)
     (regex regular-expression-p)
     (cps code-point-listp)
     (start natp)
     (ver versionp))
    :guard (regular-expression-case regex :plus)
    :returns (ends nat-listp)
    :parents nil
    ;; For each position in MIDS that is after START, in order:
    ;; the ends of the further repetitions of the repetition REGEX from it.
    (b* (((when (endp mids)) nil)
         (start (lnfix start))
         (mid (lnfix (car mids)))
         ((unless (and (regular-expression-case regex :plus)
                       (< start mid)
                       (<= mid (len cps))))
          (regular-expression-loop-match-ends-after (cdr mids) regex cps start
                                                    ver)))
      (append (regular-expression-loop-match-ends regex cps mid ver)
              (regular-expression-loop-match-ends-after (cdr mids) regex cps
                                                        start ver)))
    :measure (acl2::nat-list-measure
              (list (regular-expression-repeat-depth regex)
                    (regular-expression-count regex)
                    (nfix (- (len cps) (nfix start)))
                    0
                    (len mids))))

  :hints (("Goal" :in-theory (enable nfix fix len)))
  :verify-guards nil
  :flag-local nil

  ///

  (verify-guards regular-expression-match-ends
    :hints (("Goal" :in-theory (enable natp nfix))))

  (fty::deffixequiv-mutual regular-expression-match-ends))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends are between the start and the length of the text.

(local
 (define nat-list-between-p ((x nat-listp) (lo natp) (hi natp))
   :returns (yes/no booleanp)
   (or (endp x)
       (and (<= (lnfix lo) (lnfix (car x)))
            (<= (lnfix (car x)) (lnfix hi))
            (nat-list-between-p (cdr x) lo hi)))
   :hooks nil))

(local
 (define nat-list-min ((x nat-listp))
   :returns (min natp :rule-classes (:rewrite :type-prescription))
   (cond ((endp x) 0)
         ((endp (cdr x)) (lnfix (car x)))
         (t (min (lnfix (car x)) (nat-list-min (cdr x)))))
   :hooks nil))

(defrulel nat-list-between-p-of-append
  (equal (nat-list-between-p (append x y) lo hi)
         (and (nat-list-between-p x lo hi)
              (nat-list-between-p y lo hi)))
  :induct (len x)
  :enable (nat-list-between-p append len))

(defrulel nat-list-between-p-of-lower
  (implies (and (nat-list-between-p x lo hi)
                (<= (nfix lo2) (nfix lo)))
           (nat-list-between-p x lo2 hi))
  :induct (len x)
  :enable (nat-list-between-p len))

(defrulel nat-list-min-when-nat-list-between-p
  (implies (and (nat-list-between-p x lo hi)
                (consp x))
           (<= (nfix lo) (nat-list-min x)))
  :rule-classes :linear
  :induct (len x)
  :enable (nat-list-between-p nat-list-min len min))

(defrulel bounds-when-member-equal-and-nat-list-between-p
  (implies (and (member-equal e x)
                (nat-list-between-p x lo hi)
                (nat-listp x))
           (and (<= (nfix lo) e)
                (<= e (nfix hi))))
  :rule-classes nil
  :induct (len x)
  :enable (nat-list-between-p member-equal len nfix))

(defrulel regular-expression-match-ends-after-of-nil
  (equal (regular-expression-match-ends-after nil regex cps ver)
         nil)
  :enable regular-expression-match-ends-after)

(defrulel nat-list-between-p-of-regular-expression-match-ends-after-lemma
  (implies (and (nat-list-between-p
                 (regular-expression-match-ends-after mids regex cps ver)
                 (nat-list-min mids)
                 hi)
                (nat-list-between-p mids lo hi))
           (nat-list-between-p
            (regular-expression-match-ends-after mids regex cps ver)
            lo
            hi))
  :cases ((consp mids))
  :enable (regular-expression-match-ends-after
           nat-list-between-p
           nfix)
  :disable nat-list-between-p-of-lower
  :use (:instance nat-list-between-p-of-lower
                  (x (regular-expression-match-ends-after mids regex cps ver))
                  (lo (nat-list-min mids))
                  (lo2 lo)))

(local
 (defthm-regular-expression-match-ends-flag
   (defthm nat-list-between-p-of-regular-expression-match-ends
     (implies (natp start)
              (nat-list-between-p
               (regular-expression-match-ends regex cps start ver)
               start
               (len cps)))
     :flag regular-expression-match-ends)
   (defthm nat-list-between-p-of-regular-expression-match-ends-after
     (implies (nat-listp mids)
              (nat-list-between-p
               (regular-expression-match-ends-after mids regex cps ver)
               (nat-list-min mids)
               (len cps)))
     :flag regular-expression-match-ends-after)
   (defthm nat-list-between-p-of-regular-expression-plus-match-ends-after
     (implies (and (natp start)
                   (nat-listp mids))
              (nat-list-between-p
               (regular-expression-plus-match-ends-after mids regex cps start
                                                         ver)
               start
               (len cps)))
     :flag regular-expression-plus-match-ends-after)
   (defthm nat-list-between-p-of-regular-expression-loop-match-ends
     (implies (natp start)
              (nat-list-between-p
               (regular-expression-loop-match-ends regex cps start ver)
               start
               (len cps)))
     :flag regular-expression-loop-match-ends)
   (defthm nat-list-between-p-of-regular-expression-loop-match-ends-after
     (implies (and (natp start)
                   (nat-listp mids))
              (nat-list-between-p
               (regular-expression-loop-match-ends-after mids regex cps start
                                                         ver)
               start
               (len cps)))
     :flag regular-expression-loop-match-ends-after)
   :hints (("Goal"
            :in-theory (enable regular-expression-match-ends
                               regular-expression-match-ends-after
                               regular-expression-plus-match-ends-after
                               regular-expression-loop-match-ends
                               regular-expression-loop-match-ends-after
                               nat-list-between-p
                               nat-list-min
                               min
                               nfix
                               fix)
            :expand ((regular-expression-match-ends regex cps start ver)
                     (regular-expression-match-ends-after mids regex cps ver)
                     (regular-expression-plus-match-ends-after mids regex cps
                                                               start ver)
                     (regular-expression-loop-match-ends regex cps start ver)
                     (regular-expression-loop-match-ends-after mids regex cps
                                                               start ver)))
           (and stable-under-simplificationp
                '(:cases ((consp (cdr mids))))))))

(defruledl not-member-equal-of-regular-expression-match-ends-when-outside
  (implies (and (natp e)
                (or (< e (nfix start))
                    (< (len cps) e)))
           (not (member-equal e (regular-expression-match-ends regex
                                                               cps
                                                               start
                                                               ver))))
  :use ((:instance bounds-when-member-equal-and-nat-list-between-p
                   (x (regular-expression-match-ends regex cps start ver))
                   (lo (nfix start))
                   (hi (len cps)))
        (:instance nat-list-between-p-of-regular-expression-match-ends
                   (start (nfix start))))
  :disable nat-list-between-p-of-regular-expression-match-ends
  :enable nfix)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends are the ends of the matches.

; Check if REGEX matches from some position of MIDS, at least LO, to END,
; according to the function that gives the ends.

(local
 (define some-mid-p ((mids nat-listp)
                     (lo natp)
                     (regex regular-expression-p)
                     (cps code-point-listp)
                     (end natp)
                     (ver versionp))
   :returns (yes/no booleanp)
   (and (consp mids)
        (or (and (<= (lnfix lo) (lnfix (car mids)))
                 (member-equal (lnfix end)
                               (regular-expression-match-ends regex
                                                              cps
                                                              (car mids)
                                                              ver))
                 t)
            (some-mid-p (cdr mids) lo regex cps end ver)))
   :hooks nil))

(defrulel member-equal-of-regular-expression-match-ends-after
  (implies (and (natp end)
                (nat-listp mids))
           (iff (member-equal end
                              (regular-expression-match-ends-after mids
                                                                   regex
                                                                   cps
                                                                   ver))
                (some-mid-p mids 0 regex cps end ver)))
  :induct (len mids)
  :enable (regular-expression-match-ends-after some-mid-p len nfix))

(defrule regular-expression-match-ends-when-start-above-len
  (implies (< (len cps) (nfix start))
           (equal (regular-expression-match-ends regex cps start ver)
                  nil))
  :expand ((regular-expression-match-ends regex cps start ver)))

(defrulel member-equal-of-regular-expression-plus-match-ends-after
  (implies (and (natp end)
                (natp start)
                (nat-listp mids))
           (iff (member-equal end
                              (regular-expression-plus-match-ends-after
                               mids regex cps start ver))
                (or (and (equal end start)
                         (regular-expression-case regex :plus)
                         (<= start (len cps))
                         (member-equal start mids)
                         t)
                    (member-equal end
                                  (regular-expression-loop-match-ends-after
                                   mids regex cps start ver)))))
  :induct (len mids)
  :enable (regular-expression-plus-match-ends-after
           regular-expression-loop-match-ends-after
           member-equal
           len
           nfix))

(defrulel member-equal-of-regular-expression-loop-match-ends
  (implies (and (natp end)
                (natp start)
                (regular-expression-case regex :plus))
           (iff (member-equal end
                              (regular-expression-loop-match-ends
                               regex cps start ver))
                (or (and (equal end start)
                         (<= start (len cps)))
                    (member-equal end
                                  (regular-expression-match-ends
                                   regex cps start ver)))))
  :expand ((regular-expression-loop-match-ends regex cps start ver)
           (regular-expression-match-ends regex cps start ver))
  :enable (member-equal nfix))

(defrulel member-equal-of-regular-expression-loop-match-ends-after
  (implies (and (natp end)
                (natp start)
                (nat-listp mids)
                (regular-expression-case regex :plus))
           (iff (member-equal end
                              (regular-expression-loop-match-ends-after
                               mids regex cps start ver))
                (or (and (member-equal end mids)
                         (< start end)
                         (<= end (len cps))
                         t)
                    (some-mid-p mids (+ 1 start) regex cps end ver))))
  :induct (len mids)
  :enable (regular-expression-loop-match-ends-after
           some-mid-p
           member-equal
           len
           nfix))

(defrulel some-mid-p-split
  (implies (and (syntaxp (member-eq lo '(mid end)))
                (natp lo)
                (nat-listp mids))
           (iff (some-mid-p mids lo regex cps end ver)
                (or (and (member-equal lo mids)
                         (member-equal (nfix end)
                                       (regular-expression-match-ends regex
                                                                      cps
                                                                      lo
                                                                      ver)))
                    (some-mid-p mids (+ 1 lo) regex cps end ver))))
  :induct (len mids)
  :enable (some-mid-p len member-equal nfix))

(defrulel some-mid-p-when-nat-list-between-p
  (implies (and (syntaxp (not (equal lo ''0)))
                (nat-list-between-p mids lo (len cps))
                (natp lo)
                (nat-listp mids))
           (equal (some-mid-p mids lo regex cps end ver)
                  (some-mid-p mids 0 regex cps end ver)))
  :induct (len mids)
  :enable (some-mid-p nat-list-between-p len nfix))

(defrulel not-some-mid-p-when-end-below
  (implies (and (natp end)
                (natp lo)
                (nat-listp mids)
                (< end lo))
           (not (some-mid-p mids lo regex cps end ver)))
  :induct (len mids)
  :enable (some-mid-p
           len
           nfix
           not-member-equal-of-regular-expression-match-ends-when-outside))

(defrulel not-some-mid-p-when-end-at-most-lo-and-not-member-equal
  (implies (and (natp end)
                (natp lo)
                (nat-listp mids)
                (<= end lo)
                (not (member-equal end mids)))
           (not (some-mid-p mids lo regex cps end ver)))
  :induct (len mids)
  :enable (some-mid-p
           member-equal
           len
           nfix
           not-member-equal-of-regular-expression-match-ends-when-outside))

(defrulel not-some-mid-p-when-end-above-len
  (implies (and (natp end)
                (< (len cps) end))
           (not (some-mid-p mids lo regex cps end ver)))
  :induct (len mids)
  :enable (some-mid-p
           len
           nfix
           not-member-equal-of-regular-expression-match-ends-when-outside))

(defrulel not-some-mid-p-when-end-below-mids
  (implies (and (nat-list-between-p mids lo2 hi)
                (natp end)
                (natp lo2)
                (nat-listp mids)
                (< end lo2))
           (not (some-mid-p mids lo regex cps end ver)))
  :rule-classes nil
  :induct (len mids)
  :enable (some-mid-p
           nat-list-between-p
           len
           nfix
           not-member-equal-of-regular-expression-match-ends-when-outside))

(defrulel not-some-mid-p-of-regular-expression-match-ends-when-end-below
  (implies (and (natp start)
                (natp end)
                (< end start))
           (not (some-mid-p (regular-expression-match-ends left cps start ver)
                            lo
                            right
                            cps
                            end
                            ver)))
  :use (:instance not-some-mid-p-when-end-below-mids
                  (mids (regular-expression-match-ends left cps start ver))
                  (lo2 start)
                  (hi (len cps))
                  (regex right)))

(local
 (defthm-regular-expression-match-p-flag
   (defthm member-equal-of-regular-expression-match-ends-when-natp
     (implies (and (natp start)
                   (natp end))
              (iff (member-equal end
                                 (regular-expression-match-ends regex
                                                                cps
                                                                start
                                                                ver))
                   (regular-expression-match-p regex cps start end ver)))
     :flag regular-expression-match-p)
   (defthm some-mid-p-of-concat
     (implies (and (natp start)
                   (natp mid)
                   (natp end)
                   (regular-expression-case regex :concat)
                   (<= start mid))
              (iff (some-mid-p (regular-expression-match-ends
                                (regular-expression-concat->left regex)
                                cps start ver)
                               mid
                               (regular-expression-concat->right regex)
                               cps
                               end
                               ver)
                   (regular-expression-match-concat-p regex cps start mid end
                                                      ver)))
     :flag regular-expression-match-concat-p)
   (defthm some-mid-p-of-plus
     (implies (and (natp start)
                   (natp mid)
                   (natp end)
                   (regular-expression-case regex :plus)
                   (<= start mid))
              (iff (or (and (<= mid end)
                            (member-equal end
                                          (regular-expression-match-ends
                                           (regular-expression-plus->sub regex)
                                           cps start ver)))
                       (some-mid-p (regular-expression-match-ends
                                    (regular-expression-plus->sub regex)
                                    cps start ver)
                                   (max mid (+ 1 start))
                                   regex
                                   cps
                                   end
                                   ver))
                   (regular-expression-match-plus-p regex cps start mid end
                                                    ver)))
     :flag regular-expression-match-plus-p)
   :hints (("Goal"
            :in-theory
            (enable
             nfix
             fix
             max
             member-equal
             not-member-equal-of-regular-expression-match-ends-when-outside)
            :expand ((regular-expression-match-ends regex cps start ver)
                     (regular-expression-match-ends regex cps end ver)
                     (regular-expression-match-ends regex cps 0 ver)
                     (regular-expression-match-ends regex cps (len cps) ver)
                     (regular-expression-match-p regex cps start end ver)
                     (regular-expression-match-p regex cps start start ver)
                     (regular-expression-match-p regex cps end end ver)
                     (regular-expression-match-p regex cps 0 0 ver)
                     (regular-expression-match-p regex cps (len cps) (len cps)
                                                 ver)
                     (regular-expression-match-p regex cps start (+ 1 start)
                                                 ver)
                     (regular-expression-match-concat-p regex cps start mid end
                                                        ver)
                     (regular-expression-match-concat-p regex cps start end end
                                                        ver)
                     (regular-expression-match-plus-p regex cps start mid end
                                                      ver)
                     (regular-expression-match-plus-p regex cps start end end
                                                      ver)
                     (regular-expression-match-plus-p regex cps start start
                                                      end ver)
                     (regular-expression-match-plus-p regex cps mid mid end
                                                      ver)
                     (regular-expression-match-plus-p regex cps end end end
                                                      ver))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection regular-expression-match-theorems
  :short "The ends that @(tsee regular-expression-match-ends) gives
          are the ends of the matches
          of @(tsee regular-expression-match-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first theorem says that a position is in the list of the ends
     exactly when the regular expression matches
     from the start to that position.
     The second is the same fact as a rule that replaces
     @(tsee regular-expression-match-p):
     it is disabled, and it is for the proofs
     about regular expressions that are given,
     because the list of the ends is computed
     without a search for the place where a concatenation splits.
     The third says that a match is inside the text.")
   (xdoc::p
    "The other theorems say what the ends are
     for each kind of regular expression,
     at a position that is at most the length of the text."))

  (defrule member-equal-of-regular-expression-match-ends
    (iff (member-equal end
                       (regular-expression-match-ends regex cps start ver))
         (and (natp end)
              (regular-expression-match-p regex cps start end ver)))
    :cases ((natp end))
    :use ((:instance member-equal-of-regular-expression-match-ends-when-natp
                     (start (nfix start)))
          (:instance lemma
                     (x end)
                     (list (regular-expression-match-ends regex
                                                          cps
                                                          start
                                                          ver))))
    :disable member-equal-of-regular-expression-match-ends-when-natp
    :prep-lemmas
    ((defrule lemma
       (implies (and (member-equal x list)
                     (nat-listp list))
                (natp x))
       :rule-classes nil
       :induct (len list)
       :enable (member-equal nat-listp len))))

  (defruled regular-expression-match-p-in-terms-of-match-ends
    (equal (regular-expression-match-p regex cps start end ver)
           (and (member-equal (nfix end)
                              (regular-expression-match-ends regex
                                                             cps
                                                             start
                                                             ver))
                t))
    :use (:instance member-equal-of-regular-expression-match-ends
                    (end (nfix end)))
    :disable member-equal-of-regular-expression-match-ends)

  (defrule bounds-when-regular-expression-match-p
    (implies (regular-expression-match-p regex cps start end ver)
             (and (<= (nfix start) (nfix end))
                  (<= (nfix end) (len cps))))
    :rule-classes nil
    :expand ((regular-expression-match-p regex cps start end ver)))

  (defrule regular-expression-match-ends-when-empty
    (implies (and (regular-expression-case regex :empty)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (list (nfix start))))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-class
    (implies (and (regular-expression-case regex :class)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (if (and (< (nfix start) (len cps))
                             (character-class-contains-p
                              (regular-expression-class->class regex)
                              (code-point-fix (nth start cps))
                              ver))
                        (list (+ 1 (nfix start)))
                      nil)))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-concat
    (implies (and (regular-expression-case regex :concat)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (regular-expression-match-ends-after
                     (regular-expression-match-ends
                      (regular-expression-concat->left regex)
                      cps
                      start
                      ver)
                     (regular-expression-concat->right regex)
                     cps
                     ver)))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-after-when-not-consp
    (implies (not (consp mids))
             (equal (regular-expression-match-ends-after mids regex cps ver)
                    nil))
    :enable regular-expression-match-ends-after)

  (defrule regular-expression-match-ends-after-of-cons
    (equal (regular-expression-match-ends-after (cons mid mids) regex cps ver)
           (append (regular-expression-match-ends regex cps mid ver)
                   (regular-expression-match-ends-after mids regex cps ver)))
    :expand ((regular-expression-match-ends-after (cons mid mids)
                                                  regex
                                                  cps
                                                  ver)))

  (defrule regular-expression-match-ends-after-of-append
    (equal (regular-expression-match-ends-after (append mids1 mids2)
                                                regex
                                                cps
                                                ver)
           (append (regular-expression-match-ends-after mids1 regex cps ver)
                   (regular-expression-match-ends-after mids2 regex cps ver)))
    :induct (len mids1)
    :enable (regular-expression-match-ends-after append len))

  (defrule regular-expression-match-ends-when-group
    (implies (regular-expression-case regex :group)
             (equal (regular-expression-match-ends regex cps start ver)
                    (regular-expression-match-ends
                     (regular-expression-group->sub regex)
                     cps
                     start
                     ver)))
    :expand ((regular-expression-match-ends regex cps start ver))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-ends-when-alt
    (implies (and (regular-expression-case regex :alt)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (append (regular-expression-match-ends
                             (regular-expression-alt->left regex)
                             cps
                             start
                             ver)
                            (regular-expression-match-ends
                             (regular-expression-alt->right regex)
                             cps
                             start
                             ver))))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-start-of-text
    (implies (and (regular-expression-case regex :start-of-text)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (if (equal (nfix start) 0)
                        (list 0)
                      nil)))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-end-of-text
    (implies (and (regular-expression-case regex :end-of-text)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (if (equal (nfix start) (len cps))
                        (list (len cps))
                      nil)))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-preceded-by
    (implies (and (regular-expression-case regex :preceded-by)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (if (and (< 0 (nfix start))
                             (character-class-contains-p
                              (regular-expression-preceded-by->class regex)
                              (code-point-fix (nth (- (nfix start) 1) cps))
                              ver))
                        (list (nfix start))
                      nil)))
    :expand ((regular-expression-match-ends regex cps start ver)))

  (defrule regular-expression-match-ends-when-followed-by
    (implies (and (regular-expression-case regex :followed-by)
                  (<= (nfix start) (len cps)))
             (equal (regular-expression-match-ends regex cps start ver)
                    (if (and (< (nfix start) (len cps))
                             (character-class-contains-p
                              (regular-expression-followed-by->class regex)
                              (code-point-fix (nth start cps))
                              ver))
                        (list (nfix start))
                      nil)))
    :expand ((regular-expression-match-ends regex cps start ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lemma for natural numbers has done its work.

(local
 (in-theory
  (disable member-equal-of-regular-expression-match-ends-when-natp)))

;;;;;;;;;;;;;;;;;;;;

; A lazy repetition and the greedy one match the same stretches.

(local
 (defthm-regular-expression-match-p-flag
   (defthm regular-expression-match-p-of-plus-with-other-kind
     (implies (and (regular-expression-case regex :plus)
                   (natp start)
                   (natp end))
              (equal (regular-expression-match-p regex cps start end ver)
                     (regular-expression-match-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start end ver)))
     :rule-classes nil
     :flag regular-expression-match-p)
   (defthm regular-expression-match-concat-p-of-plus-with-other-kind
     t
     :rule-classes nil
     :flag regular-expression-match-concat-p)
   (defthm regular-expression-match-plus-p-of-plus-with-other-kind
     (implies (and (regular-expression-case regex :plus)
                   (natp start)
                   (natp mid)
                   (natp end))
              (equal (regular-expression-match-plus-p regex cps start mid end
                                                      ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start mid end ver)))
     :rule-classes nil
     :flag regular-expression-match-plus-p)
   :hints (("Goal"
            :in-theory (enable nfix)
            :expand ((regular-expression-match-p regex
                      cps start end ver)
                     (regular-expression-match-p regex
                      cps end end ver)
                     (regular-expression-match-p regex
                      cps start start ver)
                     (regular-expression-match-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps end end ver)
                     (regular-expression-match-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start start ver)
                     (regular-expression-match-plus-p
                      regex
                      cps start mid end ver)
                     (regular-expression-match-plus-p
                      regex
                      cps start start end ver)
                     (regular-expression-match-plus-p
                      regex
                      cps mid mid end ver)
                     (regular-expression-match-plus-p
                      regex
                      cps start end end ver)
                     (regular-expression-match-plus-p
                      regex
                      cps end end end ver)
                     (regular-expression-match-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start end ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start mid end ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start start end ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps mid mid end ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps start end end ver)
                     (regular-expression-match-plus-p
                      (regular-expression-plus
                       (regular-expression-plus->sub regex)
                       greedy)
                      cps end end end ver))))))

(defsection regular-expression-lazy-repetition-theorems
  :parents (regular-expression-repetitions)
  :short "A lazy repetition matches the stretches
          that the greedy one matches."
  :long
  (xdoc::topstring
   (xdoc::p
    "The two differ in the order of
     @(tsee regular-expression-match-ends) only.
     The first theorem is for @('X+?') and @('X+'),
     the second for @('X*?') and @('X*'),
     and the third for @('X??') and @('X?').
     They follow from the theorem that a choice matches
     what one of its two alternatives matches.
     There is also the theorem that a group matches
     what the regular expression in it matches."))

  (defrule regular-expression-match-p-of-regular-expression-alt
    (equal (regular-expression-match-p (regular-expression-alt left right)
                                       cps start end ver)
           (or (regular-expression-match-p left cps start end ver)
               (regular-expression-match-p right cps start end ver)))
    :expand ((regular-expression-match-p (regular-expression-alt left right)
                                         cps start end ver))
    :use ((:instance bounds-when-regular-expression-match-p (regex left))
          (:instance bounds-when-regular-expression-match-p (regex right))))

  (defrule regular-expression-match-p-of-regular-expression-group
    (equal (regular-expression-match-p (regular-expression-group index sub)
                                       cps start end ver)
           (regular-expression-match-p sub cps start end ver))
    :expand ((regular-expression-match-p (regular-expression-group index sub)
                                         cps start end ver))
    :use (:instance bounds-when-regular-expression-match-p (regex sub)))

  (defrule regular-expression-match-p-of-lazy-regular-expression-plus
    (equal (regular-expression-match-p (regular-expression-plus sub nil)
                                       cps start end ver)
           (regular-expression-match-p (regular-expression-plus sub t)
                                       cps start end ver))
    :use (:instance regular-expression-match-p-of-plus-with-other-kind
                    (regex (regular-expression-plus sub nil))
                    (greedy t)
                    (start (nfix start))
                    (end (nfix end))))

  (defrule regular-expression-match-p-of-regular-expression-lazy-star
    (equal (regular-expression-match-p (regular-expression-lazy-star regex)
                                       cps start end ver)
           (regular-expression-match-p (regular-expression-star regex)
                                       cps start end ver))
    :enable (regular-expression-lazy-star regular-expression-star))

  (defrule regular-expression-match-p-of-regular-expression-lazy-optional
    (equal (regular-expression-match-p
            (regular-expression-lazy-optional regex)
            cps start end ver)
           (regular-expression-match-p (regular-expression-optional regex)
                                       cps start end ver))
    :enable (regular-expression-lazy-optional regular-expression-optional)))

;;;;;;;;;;;;;;;;;;;;

(defxdoc regular-expression-match-order
  :parents (regular-expressions unspecified-behavior)
  :short "The order in which a matcher tries the matches
          of a regular expression."
  :long
  (xdoc::topstring
   (xdoc::p
    "These definitions are of a behavior
     that the Unicode specifications do not address
     (see @(see unspecified-behavior)).
     [UTS #18] is about the characters of the classes
     and about the positions of the boundaries;
     it does not say which match an engine finds
     when a regular expression matches several stretches of a text.
     An engine has to choose.
     Many try the alternatives of a choice in order,
     and one more repetition before none, or the reverse if lazy;
     this library has that order:")
   (xdoc::ul
    (xdoc::li
     "@(tsee regular-expression-match-ends) lists the ends
      of the matches that start at a position in that order.
      That it lists exactly the matches is a theorem,
      and does not depend on the order.")
    (xdoc::li
     "@(tsee regular-expression-search) gives the first match
      in that order, from the least start that has a match.")
    (xdoc::li
     "A lazy repetition has the matches of the greedy one,
      in another order (see @(tsee regular-expression)).")
    (xdoc::li
     "@('X*'), @('X?') and the repetitions with numbers
      are built from @('X+') in a way that decides their order:
      see @(see regular-expression-repetitions).")
    (xdoc::li
     "A match of the empty stretch by what a repetition repeats
      has two rules of its own in
      @(tsee regular-expression-match-ends).
      @(tsee regular-expression-repetitions-nonempty-p) says
      when those rules are not used."))
   (xdoc::p
    "This order has the name @(':passing')
     in @(see regular-expression-match-orders),
     which defines two more orders, @(':ending') and @(':rejecting'),
     with the same matches.
     The three differ only in the rules for a match of the empty stretch
     by what a repetition repeats;
     the third has a rule of its own for a repetition with numbers,
     and so for @('X*') and @('X?').")
   (xdoc::p
    "See @(see unicode-coverage), under the programming languages,
     for the implementations with which the orders were compared.
     This order and one of them agree where no repetition repeats a part
     that can match the empty stretch, and not always elsewhere:
     these definitions are not a sufficient model
     of that implementation.")))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-nullable-p ((regex regular-expression-p))
  :returns (yes/no booleanp)
  :short "Check if a regular expression can match an empty stretch,
          as far as its form says."
  :long
  (xdoc::topstring
   (xdoc::p
    "A character class cannot.
     The empty regular expression, the start and the end of the text
     and the tests of the code points around a position can.
     A concatenation can if both its parts can,
     a choice if one of its alternatives can,
     and a repetition @('X+') if what it repeats can.
     A repetition with numbers can
     if the regular expression that it stands for can
     (see @(tsee regular-expression-repeat-expansion)).
     A regular expression for which this is false
     matches no empty stretch:
     see the theorem
     @('not-regular-expression-match-p-of-empty-stretch-when-not-nullable').
     One for which it is true may match none either,
     for example the start of the text followed by a test."))
  (regular-expression-case
   regex
   :empty t
   :class nil
   :concat (and (regular-expression-nullable-p regex.left)
                (regular-expression-nullable-p regex.right))
   :alt (or (regular-expression-nullable-p regex.left)
            (regular-expression-nullable-p regex.right))
   :plus (regular-expression-nullable-p regex.sub)
   :repeat (regular-expression-nullable-p
            (regular-expression-repeat-expansion regex))
   :group (regular-expression-nullable-p regex.sub)
   :start-of-text t
   :end-of-text t
   :preceded-by t
   :followed-by t)
  :measure (acl2::nat-list-measure
            (list (regular-expression-repeat-depth regex)
                  (regular-expression-count regex)))
  :hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

(local
 (defthm-regular-expression-match-p-flag
   (defthm regular-expression-match-p-when-not-nullable-lemma
     (implies (and (not (regular-expression-nullable-p regex))
                   (regular-expression-match-p regex cps start end ver)
                   (natp start)
                   (natp end))
              (< start end))
     :rule-classes nil
     :flag regular-expression-match-p)
   (defthm regular-expression-match-concat-p-when-not-nullable-lemma
     (implies (and (not (regular-expression-nullable-p regex))
                   (regular-expression-match-concat-p regex cps start mid end
                                                      ver)
                   (natp start)
                   (natp mid)
                   (natp end))
              (< start end))
     :rule-classes nil
     :flag regular-expression-match-concat-p)
   (defthm regular-expression-match-plus-p-when-not-nullable-lemma
     (implies (and (not (regular-expression-nullable-p regex))
                   (regular-expression-match-plus-p regex cps start mid end
                                                    ver)
                   (natp start)
                   (natp mid)
                   (natp end))
              (< start end))
     :rule-classes nil
     :flag regular-expression-match-plus-p)
   :hints (("Goal"
            :in-theory (enable nfix)
            :expand ((regular-expression-nullable-p regex)
                     (regular-expression-match-p regex cps start end ver)
                     (regular-expression-match-p regex cps start start ver)
                     (regular-expression-match-p regex cps end end ver)
                     (regular-expression-match-concat-p regex cps start mid end
                                                        ver)
                     (regular-expression-match-concat-p regex cps start start
                                                        end ver)
                     (regular-expression-match-concat-p regex cps mid mid end
                                                        ver)
                     (regular-expression-match-concat-p regex cps start end end
                                                        ver)
                     (regular-expression-match-concat-p regex cps end end end
                                                        ver)
                     (regular-expression-match-plus-p regex cps start mid end
                                                        ver)
                     (regular-expression-match-plus-p regex cps start start end
                                                        ver)
                     (regular-expression-match-plus-p regex cps mid mid end
                                                        ver)
                     (regular-expression-match-plus-p regex cps start end end
                                                        ver)
                     (regular-expression-match-plus-p regex cps end end end
                                                        ver))))))

(defrule not-regular-expression-match-p-of-empty-stretch-when-not-nullable
  :parents (regular-expression-nullable-p)
  :short "A regular expression that cannot match an empty stretch,
          as far as its form says, matches none."
  (implies (not (regular-expression-nullable-p regex))
           (not (regular-expression-match-p regex cps start start ver)))
  :use (:instance regular-expression-match-p-when-not-nullable-lemma
                  (start (nfix start))
                  (end (nfix start))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repetitions-nonempty-p
  ((regex regular-expression-p))
  :returns (yes/no booleanp)
  :short "Check that no repetition of a regular expression
          repeats a part that can match an empty stretch,
          as far as the form of the part says."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-nullable-p).
     The repetitions are the @('X+').
     A repetition with numbers is taken
     as the regular expression that it stands for
     (see @(tsee regular-expression-repeat-expansion)),
     in which an optional part is a choice
     and a number of repetitions is that number of copies:
     neither is a repetition for this check.
     In a regular expression of this form,
     what an @('X+') repeats matches no empty stretch,
     so the two rules of @(tsee regular-expression-match-ends)
     for such matches are never used.
     Those rules are where this library and an implementation
     were found to differ:
     see @(see unicode-coverage), under the programming languages.
     @(tsee regular-expression-repeated-parts-nonempty-p) is the check
     that asks the same of the repetitions with numbers."))
  (regular-expression-case
   regex
   :empty t
   :class t
   :concat (and (regular-expression-repetitions-nonempty-p regex.left)
                (regular-expression-repetitions-nonempty-p regex.right))
   :alt (and (regular-expression-repetitions-nonempty-p regex.left)
             (regular-expression-repetitions-nonempty-p regex.right))
   :plus (and (not (regular-expression-nullable-p regex.sub))
              (regular-expression-repetitions-nonempty-p regex.sub))
   :repeat (regular-expression-repetitions-nonempty-p
            (regular-expression-repeat-expansion regex))
   :group (regular-expression-repetitions-nonempty-p regex.sub)
   :start-of-text t
   :end-of-text t
   :preceded-by t
   :followed-by t)
  :measure (acl2::nat-list-measure
            (list (regular-expression-repeat-depth regex)
                  (regular-expression-count regex)))
  :hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-repeated-parts-nonempty-p
  ((regex regular-expression-p))
  :returns (yes/no booleanp)
  :short "Check that no repetition of a regular expression,
          with numbers or not, repeats a part that can match
          an empty stretch, as far as the form of the part says."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-nullable-p).
     The repetitions are the @('X+')
     and the repetitions with numbers of the abstract syntax,
     which also write @('X*') and @('X?').
     This check asks more
     than @(tsee regular-expression-repetitions-nonempty-p),
     for which a repetition with numbers
     is the regular expression that it stands for:
     the repetition with the numbers 0 and 1
     passes that check when what it repeats does,
     and passes this one only if what it repeats
     cannot match an empty stretch either.
     In a regular expression of this form
     no rule for a match of the empty stretch
     by what a repetition repeats is ever used,
     so the three orders of @(see regular-expression-match-orders),
     which differ in those rules only, are the same order."))
  (regular-expression-case
   regex
   :empty t
   :class t
   :concat (and (regular-expression-repeated-parts-nonempty-p regex.left)
                (regular-expression-repeated-parts-nonempty-p regex.right))
   :alt (and (regular-expression-repeated-parts-nonempty-p regex.left)
             (regular-expression-repeated-parts-nonempty-p regex.right))
   :plus (and (not (regular-expression-nullable-p regex.sub))
              (regular-expression-repeated-parts-nonempty-p regex.sub))
   :repeat (and (not (regular-expression-nullable-p regex.sub))
                (regular-expression-repeated-parts-nonempty-p regex.sub))
   :group (regular-expression-repeated-parts-nonempty-p regex.sub)
   :start-of-text t
   :end-of-text t
   :preceded-by t
   :followed-by t)
  :measure (regular-expression-count regex)
  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :hooks (:fix))

; The regular expression that a repetition with numbers stands for
; has no X+ of a part that can match an empty stretch,
; if what is repeated has none and cannot match one.

(defrulel regular-expression-repetitions-nonempty-p-of-concat
  (equal (regular-expression-repetitions-nonempty-p
          (regular-expression-concat left right))
         (and (regular-expression-repetitions-nonempty-p left)
              (regular-expression-repetitions-nonempty-p right)))
  :expand ((regular-expression-repetitions-nonempty-p
            (regular-expression-concat left right))))

(defrulel regular-expression-repetitions-nonempty-p-of-alt
  (equal (regular-expression-repetitions-nonempty-p
          (regular-expression-alt left right))
         (and (regular-expression-repetitions-nonempty-p left)
              (regular-expression-repetitions-nonempty-p right)))
  :expand ((regular-expression-repetitions-nonempty-p
            (regular-expression-alt left right))))

(defrulel regular-expression-repetitions-nonempty-p-of-plus
  (equal (regular-expression-repetitions-nonempty-p
          (regular-expression-plus sub greedy))
         (and (not (regular-expression-nullable-p sub))
              (regular-expression-repetitions-nonempty-p sub)))
  :expand ((regular-expression-repetitions-nonempty-p
            (regular-expression-plus sub greedy))))

(defrulel regular-expression-repetitions-nonempty-p-of-repeat-exactly
  (implies (regular-expression-repetitions-nonempty-p regex)
           (regular-expression-repetitions-nonempty-p
            (regular-expression-repeat-exactly regex n)))
  :induct (regular-expression-repeat-exactly regex n)
  :enable regular-expression-repeat-exactly)

(defrulel regular-expression-repetitions-nonempty-p-of-repeat-at-most
  (implies (regular-expression-repetitions-nonempty-p regex)
           (regular-expression-repetitions-nonempty-p
            (regular-expression-repeat-at-most regex n greedy)))
  :induct (regular-expression-repeat-at-most regex n greedy)
  :enable (regular-expression-repeat-at-most
           regular-expression-optional
           regular-expression-lazy-optional))

(defrulel regular-expression-repetitions-nonempty-p-of-repeat-expansion
  (implies (and (regular-expression-case regex :repeat)
                (not (regular-expression-nullable-p
                      (regular-expression-repeat->sub regex)))
                (regular-expression-repetitions-nonempty-p
                 (regular-expression-repeat->sub regex)))
           (regular-expression-repetitions-nonempty-p
            (regular-expression-repeat-expansion regex)))
  :enable (regular-expression-repeat-expansion
           regular-expression-repeat-between
           regular-expression-repeat-at-least
           regular-expression-star
           regular-expression-lazy-star))

(defrule regular-expression-repetitions-nonempty-p-when-repeated-parts-nonempty
  :parents (regular-expression-repeated-parts-nonempty-p
            regular-expression-repetitions-nonempty-p)
  :short "A regular expression in which no repetition, with numbers or not,
          repeats a part that can match an empty stretch
          has no @('X+') of such a part
          when its repetitions with numbers are taken
          as the regular expressions that they stand for."
  (implies (regular-expression-repeated-parts-nonempty-p regex)
           (regular-expression-repetitions-nonempty-p regex))
  :induct (regular-expression-repeated-parts-nonempty-p regex)
  :enable regular-expression-repeated-parts-nonempty-p
  :expand ((regular-expression-repetitions-nonempty-p regex)))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-literal ((literal code-point-listp))
  :returns (regex regular-expression-p
                  :hints (("Goal"
                           :induct (regular-expression-literal literal)
                           :in-theory (enable regular-expression-literal))))
  :short "The regular expression that matches a string."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is the concatenation of the classes
     that have one code point of the string each,
     and the empty regular expression at the end.
     It matches the stretches of a text that are the string:
     see the theorem
     @('regular-expression-match-p-of-regular-expression-literal')."))
  (if (endp literal)
      (regular-expression-empty)
    (regular-expression-concat
     (regular-expression-class (character-class-of-code-point (car literal)))
     (regular-expression-literal (cdr literal))))
  :verify-guards :after-returns
  :hooks nil

  ///

  (fty::deffixequiv regular-expression-literal
    :hints (("Goal"
             :induct (regular-expression-literal literal)
             :expand ((regular-expression-literal literal)
                      (regular-expression-literal
                       (code-point-list-fix literal)))))))

;;;;;;;;;;;;;;;;;;;;

; The proof is through the ends of the matches of a literal,
; which are one position or none.

(local
 (define literal-prefix-p ((literal code-point-listp)
                           (tail code-point-listp))
   :returns (yes/no booleanp)
   (or (endp literal)
       (and (consp tail)
            (equal (code-point-fix (car literal))
                   (code-point-fix (car tail)))
            (literal-prefix-p (cdr literal) (cdr tail))))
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

(defrulel regular-expression-match-ends-of-regular-expression-literal
  (implies (<= (nfix start) (len cps))
           (equal (regular-expression-match-ends
                   (regular-expression-literal literal)
                   cps start ver)
                  (if (literal-prefix-p literal (nthcdr start cps))
                      (list (+ (nfix start) (len literal)))
                    nil)))
  :induct (literal-induction literal start)
  :enable (regular-expression-literal
           literal-prefix-p
           nthcdr-of-1+-nfix
           nfix-of-1+-nfix
           len
           fix)
  :disable member-equal-of-regular-expression-match-ends)

(defrulel literal-prefix-p-in-terms-of-take
  (implies (and (code-point-listp literal)
                (code-point-listp tail))
           (equal (literal-prefix-p literal tail)
                  (and (<= (len literal) (len tail))
                       (equal (take (len literal) tail)
                              literal))))
  :induct (literal-prefix-p literal tail)
  :enable (literal-prefix-p len take fix code-point-listp)
  :expand ((take (+ 1 (len (cdr literal))) tail)))

(defrule regular-expression-match-p-of-regular-expression-literal
  :parents (regular-expression-literal)
  :short "A literal matches the stretches of a text that are its string."
  (implies (and (code-point-listp literal)
                (code-point-listp cps))
           (equal (regular-expression-match-p
                   (regular-expression-literal literal)
                   cps start end ver)
                  (and (equal (nfix end) (+ (nfix start) (len literal)))
                       (<= (nfix end) (len cps))
                       (equal (take (len literal) (nthcdr start cps))
                              literal))))
  :cases ((<= (nfix start) (len cps)))
  :enable (regular-expression-match-p-in-terms-of-match-ends
           nfix
           fix)
  :disable member-equal-of-regular-expression-match-ends)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc regular-expression-boundaries
  :parents (regular-expressions)
  :short "The boundaries of words and of lines as regular expressions
          [UTS #18, Sections 1.4 and 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Regular expression engines have patterns
     that match the empty stretch at a boundary:
     of a word, often written @('\\b'),
     and of a line, often written @('^') and @('$').
     Here each is a regular expression
     that is made of the tests of the code point before a position
     and of the code point at a position,
     of the start and the end of the text,
     of concatenations and of choices.
     The theorems of @(see regular-expression-boundary-theorems)
     say at which positions each one matches.")
   (xdoc::p
    "[UTS #18, Section 1.4] describes the usual word boundary:
     a position between a word character
     and a character that is not one,
     or between a word character and the start or the end of the text.
     @(tsee regular-expression-class-boundary) is this
     for any character class.
     [UTS #18, RL1.4] asks which characters the class has at least
     (see @(tsee simple-word-character-p)),
     and that a nonspacing mark not be divided from its base character;
     no regular expression here does the second.")
   (xdoc::p
    "[UTS #18, Section 1.6] gives the newline sequences
     (see @(see line-boundaries)):
     seven code points, and U+000D followed by U+000A,
     which counts as one.
     The start of a line is the start of the text
     and each position just after a newline sequence;
     the end of a line is the end of the text
     and each position just before a newline sequence,
     for an engine in which the end of a line is before any newline.
     The position between U+000D and U+000A is neither.
     See @(tsee regular-expression-start-of-line)
     and @(tsee regular-expression-end-of-line).")
   (xdoc::p
    "Some engines also have a pattern for the start of a word
     and one for its end:
     see @(tsee regular-expression-class-start)
     and @(tsee regular-expression-class-end).
     The line boundaries of engines that have fewer line terminators
     than [UTS #18] are not here:
     see @(see regular-expression-line-variants).")))

;;;;;;;;;;;;;;;;;;;;

(define character-class-before-p ((class character-class-p)
                                  (cps code-point-listp)
                                  (pos natp)
                                  (ver versionp))
  :returns (yes/no booleanp)
  :parents (regular-expression-boundaries)
  :short "Check if the code point before a position of a text
          is in a character class, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is not if the position is 0 or after the end of the text."))
  (b* ((pos (lnfix pos)))
    (and (< 0 pos)
         (<= pos (len cps))
         (character-class-contains-p class
                                     (code-point-fix (nth (- pos 1) cps))
                                     ver)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define character-class-at-p ((class character-class-p)
                              (cps code-point-listp)
                              (pos natp)
                              (ver versionp))
  :returns (yes/no booleanp)
  :parents (regular-expression-boundaries)
  :short "Check if the code point at a position of a text
          is in a character class, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is not if the position is the end of the text or after it."))
  (b* ((pos (lnfix pos)))
    (and (< pos (len cps))
         (character-class-contains-p class
                                     (code-point-fix (nth pos cps))
                                     ver)))
  :guard-hints (("Goal" :in-theory (enable nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-not-preceded-by ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a position where the code point before it
          is not in a character class, or is not there."
  (regular-expression-alt
   (regular-expression-start-of-text)
   (regular-expression-preceded-by (character-class-complement class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-not-followed-by ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a position where the code point at it
          is not in a character class, or is not there."
  (regular-expression-alt
   (regular-expression-end-of-text)
   (regular-expression-followed-by (character-class-complement class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-class-boundary ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a boundary of a character class."
  :long
  (xdoc::topstring
   (xdoc::p
    "A boundary is a position where, of the code point before it
     and the code point at it, one is in the class
     and the other is not in it or is not there.
     With the class of the word characters of an engine,
     this is its word boundary, @('\\b')
     [UTS #18, Section 1.4]."))
  (regular-expression-alt
   (regular-expression-concat (regular-expression-preceded-by class)
                              (regular-expression-not-followed-by class))
   (regular-expression-concat (regular-expression-not-preceded-by class)
                              (regular-expression-followed-by class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-not-class-boundary ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a position that is not a boundary of a character class."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-class-boundary).
     With the class of the word characters of an engine,
     this is its @('\\B')."))
  (regular-expression-alt
   (regular-expression-concat (regular-expression-preceded-by class)
                              (regular-expression-followed-by class))
   (regular-expression-concat (regular-expression-not-preceded-by class)
                              (regular-expression-not-followed-by class)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-start-of-line ()
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at the start of a line [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the start of the text;
     after a code point that is a newline sequence by itself
     and is not U+000D;
     and after U+000D if U+000A does not follow it."))
  (regular-expression-alt*
   (regular-expression-start-of-text)
   (regular-expression-preceded-by
    (character-class-range-list (list (range #x000A #x000C)
                                      (range #x0085 #x0085)
                                      (range #x2028 #x2029))))
   (regular-expression-concat
    (regular-expression-preceded-by
     (character-class-of-code-point #x000D))
    (regular-expression-not-followed-by
     (character-class-of-code-point #x000A)))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-end-of-line ()
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at the end of a line [UTS #18, Section 1.6]."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, at the end of the text;
     before a code point that is a newline sequence by itself
     and is not U+000A;
     and before U+000A if U+000D does not precede it.
     This is the end of a line for an engine
     in which it is before any newline sequence;
     [UTS #18, Section 1.6] also describes engines
     in which it is only at the end of the text,
     or there and before a last newline sequence."))
  (regular-expression-alt*
   (regular-expression-end-of-text)
   (regular-expression-followed-by
    (character-class-range-list (list (range #x000B #x000D)
                                      (range #x0085 #x0085)
                                      (range #x2028 #x2029))))
   (regular-expression-concat
    (regular-expression-followed-by
     (character-class-of-code-point #x000A))
    (regular-expression-not-preceded-by
     (character-class-of-code-point #x000D)))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-class-start ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a position where code points of a character class start."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, where the code point at the position is in the class
     and the code point before it is not in the class or is not there.
     With the class of the word characters of an engine,
     this is the start of a word.
     The two parts of the test are
     @(tsee regular-expression-not-preceded-by)
     and the test of the code point at the position."))
  (regular-expression-concat (regular-expression-not-preceded-by class)
                             (regular-expression-followed-by class))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-class-end ((class character-class-p))
  :returns (regex regular-expression-p)
  :parents (regular-expression-boundaries)
  :short "The regular expression that matches the empty stretch
          at a position where code points of a character class end."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, where the code point before the position is in the class
     and the code point at it is not in the class or is not there.
     With the class of the word characters of an engine,
     this is the end of a word.
     The two parts of the test are
     the test of the code point before the position
     and @(tsee regular-expression-not-followed-by)."))
  (regular-expression-concat (regular-expression-preceded-by class)
                             (regular-expression-not-followed-by class))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defrulel code-point-fix-upper-bound
  (<= (code-point-fix x) #x10FFFF)
  :rule-classes :linear
  :use (:instance lemma (x (code-point-fix x)))
  :prep-lemmas
  ((defrule lemma
     (implies (code-point-p x)
              (<= x #x10FFFF))
     :rule-classes nil
     :enable code-point-p)))

(defrulel member-equal-of-singleton
  (iff (member-equal x (list y))
       (equal x y))
  :enable member-equal)

(defsection regular-expression-boundary-theorems
  :parents (regular-expression-boundaries)
  :short "The positions at which the boundaries match."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each theorem says that a regular expression of
     @(see regular-expression-boundaries)
     matches only empty stretches, inside the text,
     and at which positions.
     The first two are for the tests of the code point before a position
     and of the code point at a position,
     and the next two for the tests that it is not in a class.
     A boundary of a class is a position at which
     exactly one of the two code points around it is in the class.
     The start of a line is the position 0 and each position
     after a newline character,
     but for the position between U+000D and U+000A;
     the end of a line is the length of the text and each position
     before a newline character, but for that same position.
     The last two theorems are for the start and the end
     of the code points of a class."))

  (defrule regular-expression-match-p-of-regular-expression-preceded-by
    (equal (regular-expression-match-p (regular-expression-preceded-by class)
                                       cps start end ver)
           (and (equal (nfix start) (nfix end))
                (character-class-before-p class cps start ver)))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             character-class-before-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-followed-by
    (equal (regular-expression-match-p (regular-expression-followed-by class)
                                       cps start end ver)
           (and (equal (nfix start) (nfix end))
                (character-class-at-p class cps start ver)))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-not-preceded-by
    (equal (regular-expression-match-p
            (regular-expression-not-preceded-by class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (<= (nfix start) (len cps))
                (not (character-class-before-p class cps start ver))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-not-preceded-by
             character-class-before-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-not-followed-by
    (equal (regular-expression-match-p
            (regular-expression-not-followed-by class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (<= (nfix start) (len cps))
                (not (character-class-at-p class cps start ver))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-not-followed-by
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-class-boundary
    (equal (regular-expression-match-p
            (regular-expression-class-boundary class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (<= (nfix start) (len cps))
                (not (equal (character-class-before-p class cps start ver)
                            (character-class-at-p class cps start ver)))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-class-boundary
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-before-p
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule
    regular-expression-match-p-of-regular-expression-not-class-boundary
    (equal (regular-expression-match-p
            (regular-expression-not-class-boundary class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (<= (nfix start) (len cps))
                (equal (character-class-before-p class cps start ver)
                       (character-class-at-p class cps start ver))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-not-class-boundary
             regular-expression-not-preceded-by
             regular-expression-not-followed-by
             character-class-before-p
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-start-of-line
    (equal (regular-expression-match-p (regular-expression-start-of-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (before (code-point-fix (nth (- start 1) cps)))
                (at (code-point-fix (nth start cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start 0)
                      (and (newline-character-p before)
                           (not (and (equal before #x000D)
                                     (< start (len cps))
                                     (equal at #x000A))))))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-start-of-line
             regular-expression-not-followed-by
             newline-character-p
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-start-of-line))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-end-of-line
    (equal (regular-expression-match-p (regular-expression-end-of-line)
                                       cps start end ver)
           (b* ((start (nfix start))
                (before (code-point-fix (nth (- start 1) cps)))
                (at (code-point-fix (nth start cps))))
             (and (equal start (nfix end))
                  (<= start (len cps))
                  (or (equal start (len cps))
                      (and (newline-character-p at)
                           (not (and (equal at #x000A)
                                     (< 0 start)
                                     (equal before #x000D))))))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-end-of-line
             regular-expression-not-preceded-by
             newline-character-p
             character-class-contains-p
             character-class-ranges
             code-point-in-ranges-p
             code-point-in-range-p
             nfix)
    :disable (member-equal-of-regular-expression-match-ends
              (:e regular-expression-end-of-line))
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-class-start
    (equal (regular-expression-match-p
            (regular-expression-class-start class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (not (character-class-before-p class cps start ver))
                (character-class-at-p class cps start ver)))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-class-start
             regular-expression-not-preceded-by
             character-class-before-p
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps))))

  (defrule regular-expression-match-p-of-regular-expression-class-end
    (equal (regular-expression-match-p
            (regular-expression-class-end class)
            cps start end ver)
           (and (equal (nfix start) (nfix end))
                (character-class-before-p class cps start ver)
                (not (character-class-at-p class cps start ver))))
    :enable (regular-expression-match-p-in-terms-of-match-ends
             regular-expression-class-end
             regular-expression-not-followed-by
             character-class-before-p
             character-class-at-p
             nfix)
    :disable member-equal-of-regular-expression-match-ends
    :cases ((<= (nfix start) (len cps)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrulel car-of-regular-expression-match-ends
  (implies (regular-expression-match-ends regex cps start ver)
           (and (equal (nfix (car (regular-expression-match-ends
                                   regex cps start ver)))
                       (car (regular-expression-match-ends
                             regex cps start ver)))
                (member-equal
                 (car (regular-expression-match-ends regex cps start ver))
                 (regular-expression-match-ends regex cps start ver))))
  :use (:instance lemma
                  (x (regular-expression-match-ends regex cps start ver)))
  :disable member-equal-of-regular-expression-match-ends
  :prep-lemmas
  ((defrule lemma
     (implies (and (nat-listp x)
                   x)
              (and (equal (nfix (car x)) (car x))
                   (member-equal (car x) x)))
     :rule-classes nil
     :enable (nat-listp member-equal nfix))))

(define regular-expression-search-from ((regex regular-expression-p)
                                        (cps code-point-listp)
                                        (start natp)
                                        (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription)))
  :short "The first match of a regular expression in a text
          that starts at a position or after it, in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(tsee regular-expression-search),
     which is this from the position 0."))
  (b* ((start (lnfix start))
       ((unless (<= start (len cps))) (mv nil 0 0))
       (ends (regular-expression-match-ends regex cps start ver))
       ((when ends) (mv t start (lnfix (car ends)))))
    (regular-expression-search-from regex cps (+ 1 start) ver))
  :measure (nfix (- (+ 1 (len cps)) (nfix start)))
  :hints (("Goal" :in-theory (enable nfix fix natp o-p o-finp o<)))
  :hooks (:fix)

  ///

  (defret regular-expression-match-p-of-regular-expression-search-from
    (implies found
             (regular-expression-match-p regex cps match-start match-end ver))
    :hints (("Goal"
             :induct t
             :in-theory (e/d (regular-expression-match-p-in-terms-of-match-ends)
                             (member-equal-of-regular-expression-match-ends)))))

  (defret regular-expression-search-from-lower-bound
    (implies found
             (<= (nfix start) match-start))
    :rule-classes :linear
    :hints (("Goal" :induct t :in-theory (enable nfix))))

  (defruledl regular-expression-search-from-when-member-equal
    (b* (((mv found match-start &)
          (regular-expression-search-from regex cps start ver)))
      (implies (and (member-equal
                     end1
                     (regular-expression-match-ends regex cps start1 ver))
                    (natp start1)
                    (<= (nfix start) start1)
                    (<= start1 (len cps)))
               (and found
                    (<= match-start start1))))
    :induct (regular-expression-search-from regex cps start ver)
    :enable (regular-expression-search-from
             nfix-of-1+-nfix)
    :disable member-equal-of-regular-expression-match-ends)

  (defret regular-expression-search-from-when-match-p
    (implies (and (regular-expression-match-p regex cps start1 end1 ver)
                  (<= (nfix start) (nfix start1)))
             (and found
                  (<= match-start (nfix start1))))
    :hints (("Goal"
             :use ((:instance bounds-when-regular-expression-match-p
                              (start start1)
                              (end end1))
                   (:instance
                    regular-expression-search-from-when-member-equal
                    (start1 (nfix start1))
                    (end1 (nfix end1)))
                   (:instance
                    member-equal-of-regular-expression-match-ends
                    (start (nfix start1))
                    (end (nfix end1))))
             :in-theory
             (disable member-equal-of-regular-expression-match-ends)))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-search ((regex regular-expression-p)
                                   (cps code-point-listp)
                                   (ver versionp))
  :returns (mv (found booleanp)
               (match-start natp :rule-classes (:rewrite :type-prescription))
               (match-end natp :rule-classes (:rewrite :type-prescription)))
  :short "The first match of a regular expression in a text,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first result says whether the regular expression matches
     some stretch of the text.
     If it does, the other two results are the start and the end
     of the first match:
     the one that starts at the least position,
     and among those the first in the order
     of @(tsee regular-expression-match-ends).
     The theorems say that the result is a match,
     and that no match starts before it."))
  (regular-expression-search-from regex cps 0 ver)
  :hooks (:fix)

  ///

  (defret regular-expression-match-p-of-regular-expression-search
    (implies found
             (regular-expression-match-p regex cps match-start match-end ver)))

  (defret regular-expression-search-when-match-p
    (implies (regular-expression-match-p regex cps start end ver)
             (and found
                  (<= match-start (nfix start))))
    :hints (("Goal"
             :use (:instance
                   regular-expression-search-from-when-match-p
                   (start 0)
                   (start1 start)
                   (end1 end))
             :in-theory
             (disable
              regular-expression-search-from-when-match-p)))))

;;;;;;;;;;;;;;;;;;;;

(define regular-expression-search-p ((regex regular-expression-p)
                                     (cps code-point-listp)
                                     (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if a regular expression matches some stretch of a text,
          in a version of Unicode."
  (b* (((mv found & &) (regular-expression-search regex cps ver)))
    found)
  :hooks (:fix)

  ///

  (defrule regular-expression-search-p-when-match-p
    (implies (regular-expression-match-p regex cps start end ver)
             (regular-expression-search-p regex cps ver))
    :use regular-expression-search-when-match-p
    :disable regular-expression-search-when-match-p))
