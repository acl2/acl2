; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "grammar")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-side-conditions
  :parents (regex-crate)
  :short "The side conditions of the grammar of the patterns
          of the crate @('regex') that say how a text is read,
          as predicates on the trees of the grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "Some texts have more than one tree of the grammar
     (see @(see regex-grammar)).
     Eight of the sixteen side conditions of the grammar,
     @('[SC1]') to @('[SC4]') and @('[SC11]') to @('[SC14]'),
     say which of the trees of a text is the one that is read.
     The function @(tsee regex-pattern-tree-p) says of a tree
     if it is a tree of the rule @('pattern') that meets the eight.
     So the grammar and this function say what the tree of a text is,
     without a parser:
     a tree of which the function is true
     and whose characters (see @(tsee regex-tree-codes)) are the text.
     This book includes the book of the grammar and not the parser,
     as the book of the restrictions of the grammar of Rust does
     (see @(see rust$::extra-grammatical-restrictions)).
     The parser includes this book, for three functions that it calls too:
     @(tsee regex-x-after-flags) and @(tsee regex-x-after-set-flags),
     which give the state of the flag @('x') after flags,
     and @(tsee regex-next-after-hyphen).")
   (xdoc::p
    "The eight other side conditions say which texts are not patterns
     though they have such a tree.
     They are in the functions that give the pattern of a tree
     (see @(see regex-abstraction)).")
   (xdoc::h3 "Where the definitions come from")
   (xdoc::p
    "Each function states a side condition
     as the comments of the grammar state it.
     Those are written from the documentation of the crate,
     and from its parser where the documentation does not say:
     the file @('src/ast/parse.rs') of @('regex-syntax') 0.8.12
     (see @(see regex-grammar)).
     The side condition @('[SC14]') is stated as that parser does it,
     which is not what the documentation says of comments
     (see @(tsee regex-next-after-hyphen)).")
   (xdoc::p
    "The functions do not list characters or names
     that the rules of the grammar list.
     Which characters are white space,
     which pairs of characters are operators of classes
     and which texts are ASCII classes
     are asked of the grammar:
     each of the three functions
     @(tsee regex-white-space-p), @(tsee regex-class-operator-start-p)
     and @(tsee regex-ascii-class-text-p)
     makes the tree of a rule and checks that it is a tree of the grammar.")
   (xdoc::h3 "The conditions")
   (xdoc::p
    "A condition is on the trees of one rule.
     Some are on the characters of the tree,
     and some on the text that follows the tree
     up to the end of the pattern,
     which the functions take as the argument @('after').")
   (xdoc::ul
    (xdoc::li
     "@('[SC1]'), white space only with the flag @('x'):
      a tree of the rule @('ws') is empty where the flag is off,
      and where it is on it takes all the white space
      and all the comments that are there
      (see @(tsee regex-ws-condition-p)).
      A tree of the rule @('sp') takes all the white space that is there
      (see @(tsee regex-sp-condition-p)).
      That each takes all that is there says which of two rules
      has the white space where either could:
      in @('{ 2 }'), for example, where the flag is on,
      the space before the number
      is of the rule @('ws') after the brace,
      and the space after the number is of the rule @('sp')
      of the rule @('count').")
    (xdoc::li
     "@('[SC2]'), no bare white space with the flag @('x'):
      where the flag is on, a character of one of five rules
      is not white space and not @('#')
      (see @(tsee regex-bare-condition-p)).")
    (xdoc::li
     "@('[SC3]'), a comment takes its line
      (see @(tsee regex-comment-condition-p)).")
    (xdoc::li
     "@('[SC4]'), a question mark makes lazy
      (see @(tsee regex-lazy-condition-p)).")
    (xdoc::li
     "@('[SC11]'), the start of a class
      (see @(tsee regex-class-start-condition-p)).")
    (xdoc::li
     "@('[SC12]'), the operators of classes
      (see @(tsee regex-class-operator-condition-p)).")
    (xdoc::li
     "@('[SC13]'), the ASCII classes
      (see @(tsee regex-ascii-class-condition-p)).")
    (xdoc::li
     "@('[SC14]'), the ranges of classes:
      a hyphen after an item makes a range
      unless a closing bracket or a hyphen comes next
      (see @(tsee regex-item-condition-p)
      and @(tsee regex-range-condition-p)).
      The first function is on the items that are not in a range,
      and the second on the ranges."))
   (xdoc::p
    "The function @(tsee regex-side-conditions-p) goes through a tree
     with the state of the flag @('x'),
     and checks on each tree inside it the conditions of its rule
     (see @(tsee regex-rule-conditions-p)).")
   (xdoc::h3 "What is proved and what is not")
   (xdoc::p
    "The tree that the parser returns for a text
     (see @(see regex-parser)) has the characters of the text
     (see @(see regex-parser-input-decomposition)),
     it is a tree of the rule @('pattern') of the grammar
     (see @(see regex-parser-grammar-soundness)),
     and, for a text of Unicode scalar values,
     it meets the side conditions,
     so that @(tsee regex-pattern-tree-p) is true of it
     (see @(see regex-parser-side-conditions)).
     No theorem says
     that the parser returns a tree for every text that has one,
     or that a text has at most one.
     All three are tested (see @(see regex-differential-testing)):
     on the texts of the comparison with the crate,
     the predicate is true of every tree that the parser returns;
     and on random short texts, of which all the trees are made,
     the tree that the parser returns is the only one
     of which the predicate is true,
     and no tree is one if the parser returns none.
     Another test counts, for each function that states a condition,
     the texts with a tree that breaks that condition and no other one:
     without the condition, such a text would have that tree too.
     There are such texts for each function
     but @(tsee regex-bare-condition-p), of @('[SC2]'):
     every tree of the test that breaks it breaks another condition too.
     In the rules of the grammar, the rule @('ws')
     is right before each of the five rules of @('[SC2]'),
     and where the flag @('x') is on
     the condition of the rule @('ws') is that what follows it
     does not start with white space or with @('#')."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-string-codes ((string abnf::stringp))
  :returns (codes nat-listp)
  :short "The terminals of a string of the grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "A string of the grammar is a list of terminals, which are numbers,
     and of names of rules.
     The string of a tree whose leaves are all terminals
     has no name of a rule."))
  (b* (((when (endp string)) nil)
       (symbol (abnf::symbol-fix (car string)))
       (codes (regex-string-codes (cdr string))))
    (if (natp symbol)
        (cons symbol codes)
      codes))
  :hooks (:fix)

  ///

  (defruled regex-string-codes-when-nat-listp
    (implies (nat-listp string)
             (equal (regex-string-codes string)
                    string))
    :induct t
    :enable abnf::symbolp)

  (defruled regex-string-codes-of-append
    (equal (regex-string-codes (append string1 string2))
           (append (regex-string-codes string1)
                   (regex-string-codes string2)))
    :induct t
    :enable append))

;;;;;;;;;;;;;;;;;;;;

(define regex-tree-codes ((tree abnf::treep))
  :returns (codes nat-listp)
  :short "The characters of a tree: the text that the tree is of."
  :long
  (xdoc::topstring
   (xdoc::p
    "All the characters are there, in the order of the text,
     also those of the white space and of the comments."))
  (regex-string-codes (abnf::tree->string tree))
  :hooks (:fix)

  ///

  (defruled regex-tree-codes-of-tree-leafterm
    (equal (regex-tree-codes (abnf::tree-leafterm nats))
           (nat-list-fix nats))
    :enable regex-string-codes-when-nat-listp
    :expand (abnf::tree->string (abnf::tree-leafterm nats)))

  (defruled regex-tree-codes-when-tree-terminatedp
    (implies (abnf::tree-terminatedp tree)
             (equal (regex-tree-codes tree)
                    (abnf::tree->string tree)))
    :enable regex-string-codes-when-nat-listp))

;;;;;;;;;;;;;;;;;;;;

(define regex-tree-list-codes ((trees abnf::tree-listp))
  :returns (codes nat-listp)
  :short "The characters of the trees of a list, one after the other."
  (regex-string-codes (abnf::tree-list->string trees))
  :hooks (:fix)

  ///

  (defruled regex-tree-list-codes-of-cons
    (equal (regex-tree-list-codes (cons tree trees))
           (append (regex-tree-codes tree)
                   (regex-tree-list-codes trees)))
    :enable (regex-tree-codes
             regex-string-codes-of-append)
    :expand (abnf::tree-list->string (cons tree trees))))

;;;;;;;;;;;;;;;;;;;;

(define regex-tree-list-list-codes ((treess abnf::tree-list-listp))
  :returns (codes nat-listp)
  :short "The characters of the trees of the lists of a list,
          one after the other."
  (regex-string-codes (abnf::tree-list-list->string treess))
  :hooks (:fix)

  ///

  (defruled regex-tree-list-list-codes-of-cons
    (equal (regex-tree-list-list-codes (cons trees treess))
           (append (regex-tree-list-codes trees)
                   (regex-tree-list-list-codes treess)))
    :enable (regex-tree-list-codes
             regex-string-codes-of-append)
    :expand (abnf::tree-list-list->string (cons trees treess)))

  (defruled regex-tree-codes-of-tree-nonleaf
    (equal (regex-tree-codes (abnf::tree-nonleaf rulename? branches))
           (regex-tree-list-list-codes branches))
    :enable regex-tree-codes
    :expand (abnf::tree->string (abnf::tree-nonleaf rulename? branches))))

;;;;;;;;;;;;;;;;;;;;

(define regex-tree-part ((tree abnf::treep) (index natp))
  :returns (trees abnf::tree-listp)
  :short "The trees of a part of a tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "A tree of a rule has a list of trees for each part
     of the alternative of the rule that it is of:
     one tree for a part that is there once,
     and a tree for each time for a part that is repeated.
     The parts are numbered from 0.
     The result is the empty list if the tree is a leaf
     or if it has no such part."))
  (abnf::tree-case
   tree
   :leafterm nil
   :leafrule nil
   :nonleaf (abnf::tree-list-fix (nth index tree.branches)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-tree-rule-p ((tree abnf::treep) (name stringp))
  :returns (yes/no booleanp)
  :short "Check if a tree is of a rule, given by its name."
  (abnf::tree-case
   tree
   :leafterm nil
   :leafrule nil
   :nonleaf (equal tree.rulename? (abnf::rulename (acl2::str-fix name))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-white-space-p ((code natp))
  :returns (yes/no booleanp)
  :short "Check if a character is white space."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if it is a character of the rule @('white-space')
     of the grammar: the tree of that rule
     whose only leaf is the character is a tree of the grammar.
     The characters of the rule are those
     with the Unicode property White_Space,
     which are the same in the versions 16.0.0, 17.0.0 and 18.0.0
     of Unicode (the book @('tests/grammar') checks it)."))
  (regex-cst-matchp
   (abnf::tree-nonleaf (abnf::rulename "white-space")
                       (list (list (abnf::tree-leafterm
                                    (list (lnfix code))))))
   "white-space")
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ws-start-p ((text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a text starts with a character
          that the rule @('ws') can take."
  :long
  (xdoc::topstring
   (xdoc::p
    "The character is white space,
     or the @('#') with which a comment starts."))
  (and (consp text)
       (or (regex-white-space-p (car text))
           (equal (lnfix (car text)) (char-code #\#))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-after-white-space ((text nat-listp))
  :returns (rest nat-listp)
  :short "A text without the white space at its start."
  (if (and (consp text)
           (regex-white-space-p (car text)))
      (regex-after-white-space (cdr text))
    (nat-list-fix text))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-x-after-flags ((flags nat-listp) (x booleanp))
  :returns (new-x booleanp)
  :short "The state of the flag @('x') after a list of flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The list is given as its characters.
     The flag is on if the letter @('x') is before the hyphen,
     or if there is no hyphen; off if it is after the hyphen;
     and as it was if the list does not have the letter.
     If the letter is there twice, the first one counts:
     such a list breaks the side condition @('[SC6]')."))
  (cond ((endp flags) (and x t))
        ((equal (lnfix (car flags)) (char-code #\x)) t)
        ((equal (lnfix (car flags)) (char-code #\-))
         (and (not (member-equal (char-code #\x)
                                 (nat-list-fix (cdr flags))))
              x
              t))
        (t (regex-x-after-flags (cdr flags) x)))
  :hooks nil

  ///

  (fty::deffixequiv regex-x-after-flags
    :hints (("Goal"
             :induct (regex-x-after-flags flags x)
             :expand ((:free (x)
                       (regex-x-after-flags (nat-list-fix flags) x)))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-x-after-set-flags ((tree abnf::treep) (x booleanp))
  :returns (new-x booleanp)
  :short "The state of the flag @('x') after an item that sets flags."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tree is one of the rule @('set-flags'),
     whose two alternatives start with a parenthesis,
     the rule @('ws') and a question mark.
     What follows these three has the flags."))
  (abnf::tree-case
   tree
   :leafterm (and x t)
   :leafrule (and x t)
   :nonleaf (regex-x-after-flags
             (regex-tree-list-list-codes (nthcdr 3 tree.branches))
             x))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-ws-condition-p ((tree abnf::treep)
                              (x booleanp)
                              (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC1]') on a tree of the rule @('ws')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Where the flag @('x') is off, the tree has no character.
     Where the flag is on, the tree takes all the white space
     and all the comments that are there:
     what follows the tree does not start with white space or with @('#')."))
  (if x
      (not (regex-ws-start-p after))
    (not (consp (regex-tree-codes tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-sp-condition-p ((after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC1]') on a tree of the rule @('sp')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tree takes all the white space that is there,
     with the flag @('x') on or off:
     what follows the tree does not start with white space."))
  (not (and (consp after)
            (regex-white-space-p (car after))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-bare-condition-p ((tree abnf::treep) (x booleanp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC2]') on a tree of a rule
          of one character that is not escaped."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rules are @('literal'), @('class-literal'),
     @('range-end-literal'), @('one-letter-name')
     and @('property-character').
     Where the flag @('x') is on,
     the character is not white space and not @('#')."))
  (or (not x)
      (not (regex-ws-start-p (regex-tree-codes tree))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-comment-condition-p ((tree abnf::treep) (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC3]')
          on a tree of the rule @('comment')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The comment ends with a line feed, or nothing follows it.
     The rule alone lets a comment end at any character
     before the line feed of its line."))
  (or (not (consp after))
      (equal (car (last (regex-tree-codes tree))) 10))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-lazy-condition-p ((trees abnf::tree-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC4]')
          on the operators of a @('repetition')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The trees are those of the second part of the rule @('repetition'),
     each of the rule @('ws') and of an operator.
     An operator that has no question mark of its own
     is not right before an operator that starts with a question mark:
     that question mark would be its own.
     A question mark of its own makes an operator lazy:
     it is the last one of two or more characters.
     Two operators are apart if white space or a comment is between them
     and the first one is not counted;
     after a counted operator, the grammar has the question mark
     after white space and comments too."))
  (b* (((when (or (endp trees) (endp (cdr trees)))) t)
       (first (regex-tree-list-codes (regex-tree-part (car trees) 1)))
       (space (regex-tree-list-codes (regex-tree-part (cadr trees) 0)))
       (second (regex-tree-list-codes (regex-tree-part (cadr trees) 1)))
       (lazy (and (consp (cdr first))
                  (equal (car (last first)) (char-code #\?))))
       (counted (and (consp first)
                     (equal (car first) (char-code #\{)))))
    (and (or lazy
             (not (and (consp second)
                       (equal (car second) (char-code #\?))))
             (and (not counted)
                  (consp space)))
         (regex-lazy-condition-p (cdr trees))))
  :hooks nil

  ///

  (fty::deffixequiv regex-lazy-condition-p
    :hints (("Goal"
             :induct (regex-lazy-condition-p trees)
             :expand ((regex-lazy-condition-p
                       (abnf::tree-list-fix trees)))))))

;;;;;;;;;;;;;;;;;;;;

(define regex-class-start-condition-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC11]') on a tree of the rule @('class')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The parts of the rule after the opening bracket and the rule @('ws')
     are @('class-negation'), @('class-start') and @('class-set'),
     and the closing bracket.
     The negation is empty only before another character than @('^').
     The start takes all the hyphens,
     unless it is a closing bracket:
     the set does not start with a hyphen then.
     And the start is empty only before
     another character than a closing bracket."))
  (b* ((negation (regex-tree-list-codes (regex-tree-part tree 2)))
       (start (regex-tree-list-codes (regex-tree-part tree 3)))
       (set (append (regex-tree-list-codes (regex-tree-part tree 4))
                    (list (char-code #\])))))
    (and (or (consp negation)
             (not (equal (car (append start set)) (char-code #\^))))
         (or (and (consp start)
                  (equal (car start) (char-code #\])))
             (not (equal (car set) (char-code #\-))))
         (or (consp start)
             (not (equal (car set) (char-code #\]))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-class-operator-start-p ((text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a text starts with an operator of classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if the tree of the rule @('class-operator')
     whose only leaf is the first two characters of the text
     is a tree of the grammar."))
  (and (consp text)
       (consp (cdr text))
       (regex-cst-matchp
        (abnf::tree-nonleaf (abnf::rulename "class-operator")
                            (list (list (abnf::tree-leafterm
                                         (list (lnfix (car text))
                                               (lnfix (cadr text)))))))
        "class-operator"))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-class-operator-condition-p ((tree abnf::treep)
                                          (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC12]')
          on a tree of the rule @('class-unit')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text of the tree and of what follows it
     does not start with an operator."))
  (not (regex-class-operator-start-p
        (append (regex-tree-codes tree) (nat-list-fix after))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ascii-class-text-p ((text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a text is that of an ASCII class."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, if a tree of the rule @('ascii-class') has the text.
     The only tree that can is made here:
     its first leaf is the first two characters of the text,
     its last leaf the last two,
     and the name is what is between them,
     without a @('^') at the start if there is one,
     since no name of the rule @('ascii-class-name') has that character.
     The text is that of an ASCII class
     if this tree is a tree of the grammar."))
  (b* ((text (nat-list-fix text))
       (length (len text))
       ((unless (<= 4 length)) nil)
       (opening (list (car text) (cadr text)))
       (closing (nthcdr (- length 2) text))
       (middle (nat-list-fix (take (- length 4) (cddr text))))
       (negated (and (consp middle)
                     (equal (car middle) (char-code #\^))))
       (name (if negated (cdr middle) middle))
       (caret (abnf::tree-leafterm (list (char-code #\^)))))
    (regex-cst-matchp
     (abnf::tree-nonleaf
      (abnf::rulename "ascii-class")
      (list (list (abnf::tree-leafterm opening))
            (list (abnf::tree-nonleaf nil
                                      (and negated (list (list caret)))))
            (list (abnf::tree-nonleaf (abnf::rulename "ascii-class-name")
                                      (list (list (abnf::tree-leafterm
                                                   name)))))
            (list (abnf::tree-leafterm closing))))
     "ascii-class"))
  :guard-hints (("Goal" :in-theory (enable len nfix)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-ascii-class-condition-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC13]')
          on a tree of the rule @('class-unit')."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the tree is of the alternative @('class') of the rule,
     the text of the class is not that of an ASCII class."))
  (b* ((trees (regex-tree-part tree 0)))
    (not (and (consp trees)
              (regex-tree-rule-p (car trees) "class")
              (regex-ascii-class-text-p (regex-tree-codes (car trees))))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-next-after-hyphen ((text nat-listp) (x booleanp))
  :returns (next acl2::maybe-natp)
  :short "The character that comes next after the hyphen of a class,
          for the side condition @('[SC14]')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is what follows the hyphen.
     Where the flag @('x') is off,
     the character is the first one of the text.
     Where it is on, the character is the first one
     that is not white space, with one @('#') passed over before it;
     if there is none, it is the first one of the text.
     This is the function @('peek_space') of the parser of the crate
     (@('regex-syntax') 0.8.12, file @('src/ast/parse.rs')),
     which does not pass over a comment
     as the rest of that parser does (see @(see regex-grammar)).
     The result is @('nil') if the text is empty."))
  (b* ((first (and (consp text) (lnfix (car text))))
       ((unless x) first)
       (text1 (regex-after-white-space text))
       (rest (if (and (consp text1)
                      (equal (car text1) (char-code #\#)))
                 (regex-after-white-space (cdr text1))
               text1)))
    (if (consp rest)
        (lnfix (car rest))
      first))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-range-stop-p ((next acl2::maybe-natp))
  :returns (yes/no booleanp)
  :short "Check if the character that comes next after a hyphen
          is one before which the hyphen does not make a range:
          a closing bracket or a hyphen."
  (and (member-equal (acl2::maybe-natp-fix next)
                     (list (char-code #\]) (char-code #\-)))
       t)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-range-condition-p ((tree abnf::treep)
                                 (x booleanp)
                                 (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC14]')
          on a tree of the rule @('class-unit') that is a range."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the tree is of the alternative @('class-range') of the rule,
     the character that comes next after the hyphen of the range
     is not a closing bracket or a hyphen.
     The parts of the rule @('class-range') after the hyphen
     are the rule @('ws') and the end of the range."))
  (b* ((trees (regex-tree-part tree 0))
       ((unless (and (consp trees)
                     (regex-tree-rule-p (car trees) "class-range")))
        t)
       (range (car trees)))
    (not (regex-range-stop-p
          (regex-next-after-hyphen
           (append (regex-tree-list-codes (regex-tree-part range 3))
                   (regex-tree-list-codes (regex-tree-part range 4))
                   (nat-list-fix after))
           x))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-unit-with-ws-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "Check if a tree is one of those that a tree
          of the rule @('class-union') has:
          a tree of a @('class-unit') and of the rule @('ws')."
  :long
  (xdoc::topstring
   (xdoc::p
    "Such a tree is not of a rule:
     it is of the group that the rule repeats.
     No other group of the grammar starts with a @('class-unit')."))
  (abnf::tree-case
   tree
   :leafterm nil
   :leafrule nil
   :nonleaf (b* ((units (regex-tree-part tree 0)))
              (and (not tree.rulename?)
                   (consp units)
                   (regex-tree-rule-p (car units) "class-unit"))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define regex-item-condition-p ((tree abnf::treep)
                                (x booleanp)
                                (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side condition @('[SC14]')
          on a tree of a @('class-unit') that is an item
          and of the rule @('ws')."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the unit is of the alternative @('class-item') of its rule
     and a hyphen follows the tree,
     the character that comes next after the hyphen
     is a closing bracket or a hyphen:
     the item and the hyphen would be the start of a range.
     The tree has the white space and the comments
     between the item and the hyphen,
     by the side condition of the rule @('ws')."))
  (b* ((units (regex-tree-part tree 0))
       (items (and (consp units)
                   (regex-tree-part (car units) 0))))
    (or (not (consp items))
        (not (regex-tree-rule-p (car items) "class-item"))
        (not (consp after))
        (not (equal (lnfix (car after)) (char-code #\-)))
        (regex-range-stop-p (regex-next-after-hyphen (cdr after) x))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define regex-rule-conditions-p ((tree abnf::treep)
                                 (x booleanp)
                                 (after nat-listp))
  :returns (yes/no booleanp)
  :short "The side conditions on a tree that are those of its rule."
  :long
  (xdoc::topstring
   (xdoc::p
    "The conditions are on the tree itself, not on the trees inside it.
     A tree of a rule that is not here has none;
     and of the trees that are not of a rule but of a group of a rule,
     only those of a @('class-unit') and of the rule @('ws') have one."))
  (cond ((regex-tree-rule-p tree "ws") (regex-ws-condition-p tree x after))
        ((regex-tree-rule-p tree "sp") (regex-sp-condition-p after))
        ((regex-tree-rule-p tree "comment")
         (regex-comment-condition-p tree after))
        ((or (regex-tree-rule-p tree "literal")
             (regex-tree-rule-p tree "class-literal")
             (regex-tree-rule-p tree "range-end-literal")
             (regex-tree-rule-p tree "one-letter-name")
             (regex-tree-rule-p tree "property-character"))
         (regex-bare-condition-p tree x))
        ((regex-tree-rule-p tree "repetition")
         (regex-lazy-condition-p (regex-tree-part tree 1)))
        ((regex-tree-rule-p tree "class")
         (regex-class-start-condition-p tree))
        ((regex-unit-with-ws-p tree)
         (regex-item-condition-p tree x after))
        ((regex-tree-rule-p tree "class-unit")
         (and (regex-class-operator-condition-p tree after)
              (regex-ascii-class-condition-p tree)
              (regex-range-condition-p tree x after)))
        (t t))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(defines regex-side-conditions-of-trees
  :short "The side conditions on a tree and on the trees inside it."
  :long
  (xdoc::topstring
   (xdoc::p
    "The three functions take the state of the flag @('x')
     where the tree or the trees start,
     and the text that follows them up to the end of the pattern.
     They return also the state of the flag where the trees end.
     The flag goes from each tree to the next one, from left to right,
     as the side condition @('[SC1]') says:
     a tree of the rule @('set-flags') changes it
     (see @(tsee regex-x-after-set-flags));
     so does a tree of the rule @('flags'),
     which is in a group with flags before the colon
     (see @(tsee regex-x-after-flags));
     and after a tree of the rule @('group')
     the flag is as it was before the group.
     So a change is in force up to the end of the innermost group
     around it, or of the pattern, also in the alternatives that follow."))

  (define regex-side-conditions-p ((tree abnf::treep)
                                   (x booleanp)
                                   (after nat-listp))
    :returns (mv (yes/no booleanp) (new-x booleanp))
    :parents (regex-side-conditions-of-trees)
    :short "The side conditions on a tree and on the trees inside it."
    (b* ((x (and x t)))
      (abnf::tree-case
       tree
       :leafterm (mv t x)
       :leafrule (mv nil x)
       :nonleaf
       (b* (((unless (regex-rule-conditions-p tree x after)) (mv nil x))
            ((mv yes/no new-x)
             (regex-side-conditions-list-list-p tree.branches x after))
            ((unless yes/no) (mv nil x)))
         (cond ((regex-tree-rule-p tree "group") (mv t x))
               ((regex-tree-rule-p tree "set-flags")
                (mv t (regex-x-after-set-flags tree x)))
               ((regex-tree-rule-p tree "flags")
                (mv t (regex-x-after-flags (regex-tree-codes tree) x)))
               (t (mv t new-x))))))
    :measure (abnf::tree-count tree))

  (define regex-side-conditions-list-p ((trees abnf::tree-listp)
                                        (x booleanp)
                                        (after nat-listp))
    :returns (mv (yes/no booleanp) (new-x booleanp))
    :parents (regex-side-conditions-of-trees)
    :short "The side conditions on the trees of a list,
            which are one after the other in the text."
    (b* ((x (and x t))
         ((when (endp trees)) (mv t x))
         ((mv yes/no x1)
          (regex-side-conditions-p (car trees)
                                   x
                                   (append (regex-tree-list-codes (cdr trees))
                                           (nat-list-fix after))))
         ((unless yes/no) (mv nil x)))
      (regex-side-conditions-list-p (cdr trees) x1 after))
    :measure (abnf::tree-list-count trees))

  (define regex-side-conditions-list-list-p ((treess abnf::tree-list-listp)
                                             (x booleanp)
                                             (after nat-listp))
    :returns (mv (yes/no booleanp) (new-x booleanp))
    :parents (regex-side-conditions-of-trees)
    :short "The side conditions on the trees of the lists of a list,
            which are one after the other in the text."
    (b* ((x (and x t))
         ((when (endp treess)) (mv t x))
         ((mv yes/no x1)
          (regex-side-conditions-list-p
           (car treess)
           x
           (append (regex-tree-list-list-codes (cdr treess))
                   (nat-list-fix after))))
         ((unless yes/no) (mv nil x)))
      (regex-side-conditions-list-list-p (cdr treess) x1 after))
    :measure (abnf::tree-list-list-count treess))

  :hints (("Goal" :in-theory (enable o-p o-finp o<)))
  :verify-guards nil

  ///

  (verify-guards regex-side-conditions-p)

  (fty::deffixequiv-mutual regex-side-conditions-of-trees))

;;;;;;;;;;;;;;;;;;;;

(define regex-pattern-tree-p ((tree abnf::treep))
  :returns (yes/no booleanp)
  :short "Check if a tree is the tree of a pattern as it is read."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tree is a tree of the rule @('pattern') of the grammar,
     with all its leaves terminals,
     and it meets the side conditions,
     with the flag @('x') off at its start and nothing after it."))
  (and (regex-cst-matchp tree "pattern")
       (b* (((mv yes/no &) (regex-side-conditions-p tree nil nil)))
         yes/no))
  :hooks (:fix))
