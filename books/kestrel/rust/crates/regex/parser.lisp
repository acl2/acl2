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

(include-book "projects/abnf/parsing-tools/defdefparse" :dir :system)
(include-book "std/basic/two-nats-measure" :dir :system)
(include-book "xdoc/constructors" :dir :system)
(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-parser
  :parents (regex-crate)
  :short "A parser of the patterns of the crate @('regex'),
          from a text to a tree of the grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "The function @(tsee regex-parse) takes a text,
     as the list of its Unicode scalar values,
     and returns a tree of the rule @('pattern')
     of the grammar (see @(see regex-grammar)), or an error.
     The trees are those of the ABNF library (see @(tsee abnf::tree)),
     and the operations on them are those
     that @(tsee abnf::deftreeops) generates for the grammar.
     Most of the functions are generated from the rules of the grammar
     by the macros of @(tsee abnf::defdefparse),
     as in the parsers of other languages of the community books.")
   (xdoc::h3 "What the parser decides")
   (xdoc::p
    "The parser applies the eight side conditions of the grammar
     that say how a text is read:
     the three on the flag @('x') (@('[SC1]'), @('[SC2]'), @('[SC3]')),
     and the five that choose among the trees of a text
     (@('[SC4]') and @('[SC11]') to @('[SC14]')).
     So it returns at most one tree for a text.
     The tree is how the parser of the crate reads the text,
     for every text of the comparison with the crate
     that the parser of the crate accepts:
     the pattern of the tree (see @(see regex-abstraction))
     is the pattern of the syntax tree of the crate
     (see @(see regex-differential-testing)).
     The function does not apply the eight other side conditions,
     which say which texts are not patterns though they have a tree:
     a tree that it returns may break one of them.
     The functions that give the pattern of a tree apply those.")
   (xdoc::h3 "The flag x")
   (xdoc::p
    "Where the flag @('x') is off, the rule @('ws'),
     of white space and comments, has only the empty text;
     where it is on, the rule takes all the white space
     and all the comments that are there.
     The generated functions have no way to be told which,
     so they are generated twice, by the same calls of the macros,
     with the names @('regex-parse-off-...') and @('regex-parse-on-...').
     The two families differ in one function, the one for @('ws'),
     which is generated in the second
     and returns the tree of the empty text in the first.
     In the grammar, each of the rules that the side condition @('[SC2]')
     is about comes right after a @('ws'),
     so that with the flag on no white space is left for them to take;
     the comparison checks the functions against a tool
     that applies that condition itself.
     The functions that are written by hand take the state of the flag
     and call the functions of one family or of the other.
     Those for the rules in which an item can set the flag
     for the rest of its group also return its state.")
   (xdoc::h3 "The functions that are written by hand")
   (xdoc::ul
    (xdoc::li
     "The rules that recur: those from @('alternation') down to @('group'),
      and those from @('class') down to @('class-unit').
      The generated functions cannot be mutually recursive.
      In these, the choices follow the parser of the crate,
      which does not go back once it has started on a form:
      a repetition of items stops only before a bar,
      a closing parenthesis or the end of the text,
      and a repetition of the units of a class only
      before a closing bracket, an operator or the end;
      anywhere else there must be an item or a unit.
      The comments of the functions say where a side condition
      decides a choice.")
    (xdoc::li
     "The rules that can be empty and are not a single repetition:
      @('class-negation'), @('class-start'), @('flags')
      and @('property-text').
      The generated functions come with a theorem
      that they take at least one character,
      except for a rule that is one repetition of any number.")
    (xdoc::li
     "The rules whose alternatives are single characters, strings
      or ranges of characters, such as @('literal') or @('flag')
      (see @(tsee regex-parse-terminal-rule))."))
   (xdoc::h3 "What is proved and what is tested")
   (xdoc::p
    "The functions are proved to end, to return trees or errors,
     and to leave no more input than they are given.
     That a tree that @(tsee regex-parse) returns is a tree of the grammar
     whose terminals are the text is not proved; it is checked on each tree
     of the comparison with the crate, which also checks
     that the function returns a tree for each text
     that the parser of the crate accepts, and for no other text
     but those that break one of the eight side conditions
     that it does not apply (see @(see regex-differential-testing))."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules whose alternatives are single terminals.

(define regex-terminal-alternation-p ((alternation abnf::alternationp))
  :returns (yes/no booleanp)
  :short "Check that each alternative of an alternation
          is one terminal notation."
  :long
  (xdoc::topstring
   (xdoc::p
    "That is, a string of characters that is not empty,
     a list of numbers that is not empty, or a range of numbers.
     A rule with such alternatives is parsed
     by @(tsee regex-parse-terminal-rule)."))
  (b* (((when (endp alternation)) t)
       (concatenation (car alternation))
       ((unless (and (consp concatenation)
                     (endp (cdr concatenation))))
        nil)
       ((abnf::repetition repetition) (car concatenation))
       ((unless (equal repetition.range
                       (abnf::make-repeat-range
                        :min 1
                        :max (acl2::nati-finite 1))))
        nil)
       (terminal
        (abnf::element-case
         repetition.element
         :num-val (abnf::num-val-case
                   repetition.element.get
                   :direct (consp repetition.element.get.get)
                   :range (<= repetition.element.get.min
                              repetition.element.get.max))
         :char-val (abnf::char-val-case
                    repetition.element.get
                    :insensitive
                    (consp (str::explode repetition.element.get.get))
                    :sensitive
                    (consp (str::explode repetition.element.get.get)))
         :rulename nil
         :group nil
         :option nil
         :prose-val nil)))
    (and terminal
         (regex-terminal-alternation-p (cdr alternation)))))

(define regex-parse-terminals ((alternation abnf::alternationp)
                               (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse the first alternative, of single terminal notations,
          that the input starts with."
  (b* (((when (endp alternation))
        (mv (fty::reserrf :no-alternative) (nat-list-fix input)))
       (concatenation (car alternation))
       ((unless (consp concatenation))
        (mv (fty::reserrf :not-terminal) (nat-list-fix input)))
       (element (abnf::repetition->element (car concatenation)))
       ((mv tree rest)
        (abnf::element-case
         element
         :num-val (abnf::num-val-case
                   element.get
                   :direct (abnf::parse-direct element.get.get input)
                   :range (if (<= element.get.min element.get.max)
                              (abnf::parse-range element.get.min
                                                 element.get.max
                                                 input)
                            (mv (fty::reserrf :not-terminal)
                                (nat-list-fix input))))
         :char-val (abnf::char-val-case
                    element.get
                    :insensitive (abnf::parse-ichars element.get.get input)
                    :sensitive (abnf::parse-schars element.get.get input))
         :rulename (mv (fty::reserrf :not-terminal) (nat-list-fix input))
         :group (mv (fty::reserrf :not-terminal) (nat-list-fix input))
         :option (mv (fty::reserrf :not-terminal) (nat-list-fix input))
         :prose-val (mv (fty::reserrf :not-terminal) (nat-list-fix input))))
       ((when (and (not (fty::reserrp tree))
                   (< (len rest) (len input))))
        (mv tree rest)))
    (regex-parse-terminals (cdr alternation) input))
  :measure (len alternation)
  :hooks (:fix)
  ///

  (defret len-of-regex-parse-terminals-<=
    (<= (len rest-input)
        (len input))
    :rule-classes :linear)

  (defret len-of-regex-parse-terminals-<
    (implies (not (fty::reserrp tree))
             (< (len rest-input)
                (len input)))
    :rule-classes :linear))

(define regex-parse-terminal-rule ((name stringp)
                                   (alternation abnf::alternationp)
                                   (input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse an instance of a rule whose alternatives
          are single terminal notations."
  :long
  (xdoc::topstring
   (xdoc::p
    "The tree is the one of the rule with the leaf of the terminals.
     The parsing functions that @(tsee abnf::defdefparse) generates
     take long to admit for a rule of seven or more alternatives,
     so the rules of this sort, whatever the number of their alternatives,
     are parsed by this function,
     which goes through the alternatives of the rule as data.
     The macro @('def-regex-parse-terminals') defines,
     for such a rule, the constant with its alternatives,
     checks them with @(tsee regex-terminal-alternation-p),
     and defines the two names that the generated functions call
     as macros for a call of this function."))
  (b* (((mv tree rest) (regex-parse-terminals alternation input))
       ((when (fty::reserrp tree)) (mv (fty::reserrf-push tree) rest)))
    (mv (abnf::make-tree-nonleaf :rulename? (abnf::rulename name)
                                 :branches (list (list tree)))
        rest))
  :hooks (:fix)
  ///

  (defret len-of-regex-parse-terminal-rule-<=
    (<= (len rest-input)
        (len input))
    :rule-classes :linear)

  (defret len-of-regex-parse-terminal-rule-<
    (implies (not (fty::reserrp tree))
             (< (len rest-input)
                (len input)))
    :rule-classes :linear))

(defmacro def-regex-parse-terminals (rulename)
  (b* ((name (str::upcase-string rulename))
       (alternatives (packn-pos (list '*regex- name '-alternatives*) 'rust))
       (off (packn-pos (list 'regex-parse-off- name) 'rust))
       (on (packn-pos (list 'regex-parse-on- name) 'rust)))
    `(progn
       (defconst ,alternatives
         (abnf::lookup-rulename (abnf::rulename ,rulename) *regex-grammar*))
       (assert-event (regex-terminal-alternation-p ,alternatives))
       (defmacro ,off (input)
         (list 'regex-parse-terminal-rule ,rulename ',alternatives input))
       (defmacro ,on (input)
         (list 'regex-parse-terminal-rule ,rulename ',alternatives input)))))

(def-regex-parse-terminals "white-space")
(def-regex-parse-terminals "line-feed")
(def-regex-parse-terminals "not-line-feed")
(def-regex-parse-terminals "backslash")
(def-regex-parse-terminals "digit")
(def-regex-parse-terminals "letter")
(def-regex-parse-terminals "non-ascii")
(def-regex-parse-terminals "dot")
(def-regex-parse-terminals "flag")
(def-regex-parse-terminals "literal")
(def-regex-parse-terminals "one-letter-name")
(def-regex-parse-terminals "property-character")
(def-regex-parse-terminals "escaped-punctuation")
(def-regex-parse-terminals "class-operator")
(def-regex-parse-terminals "class-literal")
(def-regex-parse-terminals "range-end-literal")
(def-regex-parse-terminals "ascii-class-name")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The two families of generated parsing functions.

(xdoc::without-xdoc

 (abnf::defdefparse regex-off
   :package "RUST"
   :grammar *regex-grammar*
   :prefix regex-parse-off)

 (abnf::defdefparse regex-on
   :package "RUST"
   :grammar *regex-grammar*
   :prefix regex-parse-on)

 (defmacro def-regex-parse (kind &rest args)
   `(progn (,(packn-pos (list 'defparse-regex-off- kind) 'rust) ,@args)
           (,(packn-pos (list 'defparse-regex-on- kind) 'rust) ,@args)))

 (def-regex-parse group-table
   "( white-space / comment )" group-white-space-or-comment
   "( ws digit )" group-ws-digit
   "( ws repetition-operator )" group-ws-repetition-operator
   "( %s\"A\" / %s\"z\" / %s\"B\" / \"<\" / \">\" )" group-assertion-letter
   "( boundary-letter ws )" group-boundary-letter-ws
   "( %s\"d\" / %s\"D\" / %s\"s\" / %s\"S\" / %s\"w\" / %s\"W\" )"
   group-perl-letter
   "( %s\"p\" / %s\"P\" )" group-p
   "( one-letter-name / \"{\" property-text \"}\" )" group-property-name
   "( ws property-character )" group-ws-property-character
   "( %s\"a\" / %s\"f\" / %s\"t\" / %s\"n\" / %s\"r\" / %s\"v\" )"
   group-escape-letter
   "( two-hex-digits / braced-hex )" group-two-hex-digits
   "( four-hex-digits / braced-hex )" group-four-hex-digits
   "( eight-hex-digits / braced-hex )" group-eight-hex-digits
   "( hex-digit ws )" group-hex-digit-ws
   "( \"-\" ws )" group-hyphen-ws)

 (def-regex-parse option-table
   "[ line-feed ]" option-line-feed
   "[ \"?\" ]" option-question-mark
   "[ ws \"?\" ]" option-ws-question-mark
   "[ \",\" ws [ count ws ] ]" option-comma-count
   "[ count ws ]" option-count-ws
   "[ \"-\" 1*flag ]" option-hyphen-flags
   "[ %s\"P\" ]" option-p
   "[ \"^\" ws ]" option-caret-ws
   "[ \"^\" ]" option-caret)

 (def-regex-parse repetition-table
   "*( white-space / comment )" repetition-*-white-space-or-comment
   "*white-space" repetition-*-white-space
   "*not-line-feed" repetition-*-not-line-feed
   "*( ws digit )" repetition-*-ws-digit
   "*( ws repetition-operator )" repetition-*-ws-repetition-operator
   "*flag" repetition-*-flag
   "1*flag" repetition-1*-flag
   "*group-name-continue" repetition-*-group-name-continue
   "*( boundary-letter ws )" repetition-*-boundary-letter-ws
   "1*( boundary-letter ws )" repetition-1*-boundary-letter-ws
   "*( ws property-character )" repetition-*-ws-property-character
   "*( hex-digit ws )" repetition-*-hex-digit-ws
   "1*( hex-digit ws )" repetition-1*-hex-digit-ws
   "*( \"-\" ws )" repetition-*-hyphen-ws)

 ; White space and comments.  Where the flag x is off,
 ; the rule ws has only the empty text [SC1].

 (def-regex-parse *-rulename "not-line-feed")
 (def-regex-parse option "[ line-feed ]")
 (def-regex-parse rulename "comment")
 (def-regex-parse group "( white-space / comment )")
 (def-regex-parse *-group "( white-space / comment )")
 (defparse-regex-on-rulename "ws")

 (define regex-parse-off-ws ((input nat-listp))
   :returns (mv (tree abnf::tree-resultp)
                (rest-input nat-listp))
   (mv (abnf::make-tree-nonleaf :rulename? (abnf::rulename "ws")
                                :branches (list nil))
       (nat-list-fix input))
   :hooks (:fix)
   ///
   (defret len-of-regex-parse-off-ws
     (equal (len rest-input)
            (len input))))

 (def-regex-parse *-rulename "white-space")
 (def-regex-parse rulename "sp")

 ; Repetitions.

 (def-regex-parse group "( ws digit )")
 (def-regex-parse *-group "( ws digit )")
 (def-regex-parse rulename "number")
 (def-regex-parse rulename "count")
 (def-regex-parse option "[ count ws ]")
 (def-regex-parse option "[ \",\" ws [ count ws ] ]")
 (def-regex-parse rulename "counted-operator")
 (def-regex-parse option "[ \"?\" ]")
 (def-regex-parse option "[ ws \"?\" ]")
 (def-regex-parse rulename "repetition-operator")
 (def-regex-parse group "( ws repetition-operator )")
 (def-regex-parse *-group "( ws repetition-operator )")

 ; Flags and names of groups.

 (def-regex-parse *-rulename "flag")
 (def-regex-parse 1*-rulename "flag")
 (def-regex-parse option "[ \"-\" 1*flag ]")
 (def-regex-parse rulename "set-flags")
 (def-regex-parse option "[ %s\"P\" ]")
 (def-regex-parse rulename "group-name-start")
 (def-regex-parse rulename "group-name-continue")
 (def-regex-parse *-rulename "group-name-continue")
 (def-regex-parse rulename "group-name")

 ; Assertions.

 (def-regex-parse rulename "boundary-letter")
 (def-regex-parse group "( boundary-letter ws )")
 (def-regex-parse *-group "( boundary-letter ws )")
 (def-regex-parse 1*-group "( boundary-letter ws )")
 (def-regex-parse rulename "boundary-name")
 (def-regex-parse group "( %s\"A\" / %s\"z\" / %s\"B\" / \"<\" / \">\" )")
 (def-regex-parse rulename "assertion")

 ; Perl classes.

 (def-regex-parse group
   "( %s\"d\" / %s\"D\" / %s\"s\" / %s\"S\" / %s\"w\" / %s\"W\" )")
 (def-regex-parse rulename "perl-class")

 ; Unicode classes.  The rule property-text can be empty, and is not
 ; of the one form of such rules that the generated macros take.

 (def-regex-parse group "( ws property-character )")
 (def-regex-parse *-group "( ws property-character )")

 (defmacro def-regex-parse-property-text (mode)
   `(define ,(packn-pos (list 'regex-parse- mode '-property-text) 'rust)
      ((input nat-listp))
      :returns (mv (tree abnf::tree-resultp)
                   (rest-input nat-listp))
      (b* (((mv trees input)
            (,(packn-pos (list 'regex-parse- mode
                               '-repetition-*-ws-property-character)
                         'rust)
             input))
           ((mv ws input)
            (,(packn-pos (list 'regex-parse- mode '-ws) 'rust) input))
           ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input)))
        (mv (abnf::make-tree-nonleaf
             :rulename? (abnf::rulename "property-text")
             :branches (list trees (list ws)))
            input))
      :hooks (:fix)
      ///
      (defret ,(packn-pos (list 'len-of-regex-parse- mode '-property-text)
                          'rust)
        (<= (len rest-input)
            (len input))
        :rule-classes :linear)))

 (def-regex-parse-property-text off)
 (def-regex-parse-property-text on)

 (def-regex-parse group "( %s\"p\" / %s\"P\" )")
 (def-regex-parse group "( one-letter-name / \"{\" property-text \"}\" )")
 (def-regex-parse rulename "unicode-class")

 ; Escapes of single characters.

 (def-regex-parse rulename "hex-digit")
 (def-regex-parse group
   "( %s\"a\" / %s\"f\" / %s\"t\" / %s\"n\" / %s\"r\" / %s\"v\" )")
 (def-regex-parse rulename "two-hex-digits")
 (def-regex-parse rulename "four-hex-digits")
 (def-regex-parse rulename "eight-hex-digits")
 (def-regex-parse group "( hex-digit ws )")
 (def-regex-parse *-group "( hex-digit ws )")
 (def-regex-parse 1*-group "( hex-digit ws )")
 (def-regex-parse rulename "braced-hex")
 (def-regex-parse group "( two-hex-digits / braced-hex )")
 (def-regex-parse group "( four-hex-digits / braced-hex )")
 (def-regex-parse group "( eight-hex-digits / braced-hex )")
 (def-regex-parse rulename "escape")

 ; What a bracketed class is made of.

 (def-regex-parse rulename "class-escape")
 (def-regex-parse rulename "class-item")
 (def-regex-parse rulename "range-end")
 (def-regex-parse option "[ \"^\" ]")
 (def-regex-parse rulename "ascii-class")
 (def-regex-parse group "( \"-\" ws )")
 (def-regex-parse *-group "( \"-\" ws )")
 (def-regex-parse option "[ \"^\" ws ]"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions that are written by hand.

(defmacro regex-cst (name &rest branches)
  `(abnf::make-tree-nonleaf
    :rulename? ,(and name `(abnf::rulename ,name))
    :branches (list ,@branches)))

(defmacro regex-parse-in-mode (name input x)
  `(if ,x
       (,(packn-pos (list 'regex-parse-on- name) 'rust) ,input)
     (,(packn-pos (list 'regex-parse-off- name) 'rust) ,input)))

(local (in-theory (enable abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error
                          abnf::tree-list-listp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;

(define regex-x-after-flags ((flags abnf::stringp) (x booleanp))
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
        ((equal (car flags) (char-code #\x)) t)
        ((equal (car flags) (char-code #\-))
         (and (not (member-equal (char-code #\x) (cdr flags)))
              x
              t))
        (t (regex-x-after-flags (cdr flags) x)))
)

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
             (abnf::tree-list-list->string (nthcdr 3 tree.branches))
             x))
)

;;;;;;;;;;;;;;;;;;;;

(define regex-next-after-hyphen ((input nat-listp) (x booleanp))
  :returns (next acl2::maybe-natp)
  :short "The character that comes next after the hyphen of a class,
          for the side condition @('[SC14]')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The input is what follows the hyphen.
     Where the flag @('x') is off,
     the character is the first one of the input.
     Where it is on, the character is the first one
     that is not white space, with one @('#') passed over before it;
     if there is none, it is the first one of the input.
     This is the function @('peek_space') of the parser of the crate
     (@('regex-syntax') 0.8.12, file @('src/ast/parse.rs')),
     which does not pass over a comment
     as the rest of that parser does (see @(see regex-grammar))."))
  (b* ((first (and (consp input) (lnfix (car input))))
       ((unless x) first)
       ((mv & input1) (regex-parse-on-sp input))
       ((mv mark input2) (abnf::parse-ichars "#" input1))
       ((mv & input3) (regex-parse-on-sp input2))
       (rest (if (fty::reserrp mark) input1 input3)))
    (if (consp rest)
        (lnfix (car rest))
      first))
)

;;;;;;;;;;;;;;;;;;;;

(define regex-parse-class-start ((input nat-listp) (x booleanp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse a @('class-start')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The second alternative of the rule is tried first,
     and the first one takes all the hyphens (@('[SC11]')).
     The rule can be empty,
     and is not of the one form of such rules
     that the generated macros take."))
  (b* (((mv bracket input1) (abnf::parse-ichars "]" input))
       ((when (fty::reserrp bracket))
        (b* (((mv trees input)
              (regex-parse-in-mode repetition-*-hyphen-ws input x)))
          (mv (regex-cst "class-start" trees) input)))
       ((mv ws input2) (regex-parse-in-mode ws input1 x))
       ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2)))
    (mv (regex-cst "class-start" (list bracket) (list ws)) input2))
  ///

  (defret len-of-regex-parse-class-start
    (<= (len rest-input)
        (len input))
    :rule-classes :linear))

(define regex-parse-flags ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse a @('flags')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The rule can be empty,
     and is not of the one form of such rules
     that the generated macros take."))
  (b* (((mv trees input) (regex-parse-off-repetition-*-flag input))
       ((mv option input) (regex-parse-off-option-hyphen-flags input))
       ((when (fty::reserrp option)) (mv (fty::reserrf-push option) input)))
    (mv (regex-cst "flags" trees (list option)) input))
  ///

  (defret len-of-regex-parse-flags
    (<= (len rest-input)
        (len input))
    :rule-classes :linear))

(define regex-parse-simple-atom ((input nat-listp) (x booleanp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse what an @('atom') is when it is neither
          a @('group') nor a @('class')."
  :long
  (xdoc::topstring
   (xdoc::p
    "The six alternatives are tried in the order of the rule.
     The tree is the one of the alternative."))
  (b* (((mv tree rest) (regex-parse-off-dot input))
       ((unless (fty::reserrp tree)) (mv tree rest))
       ((mv tree rest) (regex-parse-in-mode assertion input x))
       ((unless (fty::reserrp tree)) (mv tree rest))
       ((mv tree rest) (regex-parse-off-perl-class input))
       ((unless (fty::reserrp tree)) (mv tree rest))
       ((mv tree rest) (regex-parse-in-mode unicode-class input x))
       ((unless (fty::reserrp tree)) (mv tree rest))
       ((mv tree rest) (regex-parse-in-mode escape input x))
       ((unless (fty::reserrp tree)) (mv tree rest)))
    (regex-parse-off-literal input))
  ///

  (defret len-of-regex-parse-simple-atom-<=
    (<= (len rest-input)
        (len input))
    :rule-classes :linear)

  (defret len-of-regex-parse-simple-atom-<
    (implies (not (fty::reserrp tree))
             (< (len rest-input)
                (len input)))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;

(defines regex-parse-classes
  :short "Parse a @('class') and the rules that it recurs through."

  (define regex-parse-class ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('class')."
    (b* (((mv open input1) (abnf::parse-ichars "[" input))
         ((when (fty::reserrp open)) (mv (fty::reserrf-push open) input1))
         ((unless (mbt (< (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1))
         ((mv ws input2) (regex-parse-in-mode ws input1 x))
         ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2))
         ((mv caret input3) (regex-parse-in-mode option-caret-ws input2 x))
         ((when (fty::reserrp caret)) (mv (fty::reserrf-push caret) input3))
         ((mv start input4) (regex-parse-class-start input3 x))
         ((when (fty::reserrp start)) (mv (fty::reserrf-push start) input4))
         ((mv set input5) (regex-parse-class-set input4 x))
         ((when (fty::reserrp set)) (mv (fty::reserrf-push set) input5))
         ((mv close input6) (abnf::parse-ichars "]" input5))
         ((when (fty::reserrp close)) (mv (fty::reserrf-push close) input6)))
      (mv (regex-cst "class"
                     (list open)
                     (list ws)
                     (list (regex-cst "class-negation" (list caret)))
                     (list start)
                     (list set)
                     (list close))
          input6))
    :measure (two-nats-measure (len input) 0))

  (define regex-parse-class-set ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('class-set')."
    (b* (((mv union input1) (regex-parse-class-union input x))
         ((when (fty::reserrp union)) (mv (fty::reserrf-push union) input1))
         ((unless (mbt (<= (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1))
         ((mv trees input2) (regex-parse-class-set-rest input1 x))
         ((when (fty::reserrp trees)) (mv (fty::reserrf-push trees) input2)))
      (mv (regex-cst "class-set" (list union) trees) input2))
    :measure (two-nats-measure (len input) 5))

  (define regex-parse-class-set-rest ((input nat-listp) (x booleanp))
    :returns (mv (trees abnf::tree-list-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('*( class-operator ws class-union )')."
    (b* (((mv operator input1) (regex-parse-off-class-operator input))
         ((when (fty::reserrp operator)) (mv nil (nat-list-fix input)))
         ((unless (mbt (< (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1))
         ((mv ws input2) (regex-parse-in-mode ws input1 x))
         ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2))
         ((mv union input3) (regex-parse-class-union input2 x))
         ((when (fty::reserrp union)) (mv (fty::reserrf-push union) input3))
         ((unless (mbt (<= (len input3) (len input2))))
          (mv (fty::reserrf :impossible) input3))
         ((mv trees input4) (regex-parse-class-set-rest input3 x))
         ((when (fty::reserrp trees)) (mv (fty::reserrf-push trees) input4)))
      (mv (cons (regex-cst nil (list operator) (list ws) (list union))
                trees)
          input4))
    :measure (two-nats-measure (len input) 4))

  (define regex-parse-class-union ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('class-union')."
    (b* (((mv trees input1) (regex-parse-class-units input x))
         ((when (fty::reserrp trees)) (mv (fty::reserrf-push trees) input1)))
      (mv (regex-cst "class-union" trees) input1))
    :measure (two-nats-measure (len input) 3))

  (define regex-parse-class-units ((input nat-listp) (x booleanp))
    :returns (mv (trees abnf::tree-list-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('*( class-unit ws )')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The repetition stops before a closing bracket,
       before an operator of a class (@('[SC12]')),
       and at the end of the input.
       Anywhere else there must be a @('class-unit')."))
    (b* (((when (or (endp input)
                    (equal (car input) (char-code #\]))))
          (mv nil (nat-list-fix input)))
         ((mv operator &) (regex-parse-off-class-operator input))
         ((unless (fty::reserrp operator)) (mv nil (nat-list-fix input)))
         ((mv unit input1) (regex-parse-class-unit input x))
         ((when (fty::reserrp unit)) (mv (fty::reserrf-push unit) input1))
         ((unless (mbt (< (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1))
         ((mv ws input2) (regex-parse-in-mode ws input1 x))
         ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2))
         ((mv trees input3) (regex-parse-class-units input2 x))
         ((when (fty::reserrp trees)) (mv (fty::reserrf-push trees) input3)))
      (mv (cons (regex-cst nil (list unit) (list ws)) trees) input3))
    :measure (two-nats-measure (len input) 2))

  (define regex-parse-class-unit ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('class-unit')."
    :long
    (xdoc::topstring
     (xdoc::p
      "At an opening bracket, the unit is an ASCII class if it can be one
       (@('[SC13]')), and otherwise a class.
       Elsewhere it starts with an item.
       If a hyphen comes after the item and the white space of the mode,
       and the character that comes next after the hyphen
       (see @(tsee regex-next-after-hyphen))
       is neither a closing bracket nor a hyphen,
       the unit is a range, or the text is not a pattern (@('[SC14]')).
       Otherwise the unit is the item."))
    (b* (((when (and (consp input)
                     (equal (car input) (char-code #\[))))
          (b* (((mv ascii input1) (regex-parse-off-ascii-class input))
               ((unless (fty::reserrp ascii))
                (mv (regex-cst "class-unit" (list ascii)) input1))
               ((mv class input2) (regex-parse-class input x))
               ((when (fty::reserrp class))
                (mv (fty::reserrf-push class) input2)))
            (mv (regex-cst "class-unit" (list class)) input2)))
         ((mv item input1) (regex-parse-in-mode class-item input x))
         ((when (fty::reserrp item)) (mv (fty::reserrf-push item) input1))
         ((mv ws1 input2) (regex-parse-in-mode ws input1 x))
         ((when (fty::reserrp ws1)) (mv (fty::reserrf-push ws1) input2))
         ((mv hyphen input3) (abnf::parse-ichars "-" input2))
         ((when (or (fty::reserrp hyphen)
                    (member-equal (regex-next-after-hyphen input3 x)
                                  (list (char-code #\]) (char-code #\-)))))
          (mv (regex-cst "class-unit" (list item)) input1))
         ((mv ws2 input4) (regex-parse-in-mode ws input3 x))
         ((when (fty::reserrp ws2)) (mv (fty::reserrf-push ws2) input4))
         ((mv end input5) (regex-parse-in-mode range-end input4 x))
         ((when (fty::reserrp end)) (mv (fty::reserrf-push end) input5)))
      (mv (regex-cst "class-unit"
                     (list (regex-cst "class-range"
                                      (list item)
                                      (list ws1)
                                      (list hyphen)
                                      (list ws2)
                                      (list end))))
          input5))
    :measure (two-nats-measure (len input) 1))

  :hints (("Goal" :in-theory (enable o< o-finp two-nats-measure)))
  :verify-guards nil
  ///

  (std::defret-mutual len-of-regex-parse-classes
    (defret len-of-regex-parse-class-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
      :fn regex-parse-class)
    (defret len-of-regex-parse-class-set-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-set input x)))))
      :fn regex-parse-class-set)
    (defret len-of-regex-parse-class-set-rest-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-set-rest input x)))))
      :fn regex-parse-class-set-rest)
    (defret len-of-regex-parse-class-union-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-union input x)))))
      :fn regex-parse-class-union)
    (defret len-of-regex-parse-class-units-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-units input x)))))
      :fn regex-parse-class-units)
    (defret len-of-regex-parse-class-unit-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))))
      :fn regex-parse-class-unit))

  (std::defret-mutual len-of-regex-parse-classes-<
    (defret len-of-regex-parse-class-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
      :fn regex-parse-class)
    (defret len-of-regex-parse-class-unit-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))))
      :fn regex-parse-class-unit)
    :skip-others t)

  (verify-guards regex-parse-class))

;;;;;;;;;;;;;;;;;;;;

(defines regex-parse-patterns
  :short "Parse an @('alternation') and the rules that it recurs through."
  :long
  (xdoc::topstring
   (xdoc::p
    "The functions take the state of the flag @('x')
     where their text starts.
     Those of the rules in which an item can set the flag
     for what follows in the same group
     also return its state where their text ends."))

  (define regex-parse-alternation ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp)
                 (new-x booleanp))
    :short "Parse an @('alternation')."
    (b* (((mv concatenation input1 x1) (regex-parse-concatenation input x))
         ((when (fty::reserrp concatenation))
          (mv (fty::reserrf-push concatenation) input1 x1))
         ((unless (mbt (<= (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1 x1))
         ((mv trees input2 x2) (regex-parse-alternation-rest input1 x1))
         ((when (fty::reserrp trees))
          (mv (fty::reserrf-push trees) input2 x2)))
      (mv (regex-cst "alternation" (list concatenation) trees) input2 x2))
    :measure (two-nats-measure (len input) 7))

  (define regex-parse-alternation-rest ((input nat-listp) (x booleanp))
    :returns (mv (trees abnf::tree-list-resultp)
                 (rest-input nat-listp)
                 (new-x booleanp))
    :short "Parse a @('*( \"|\" concatenation )')."
    (b* (((mv bar input1) (abnf::parse-ichars "|" input))
         ((when (fty::reserrp bar)) (mv nil (nat-list-fix input) (and x t)))
         ((unless (mbt (< (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1 (and x t)))
         ((mv concatenation input2 x2) (regex-parse-concatenation input1 x))
         ((when (fty::reserrp concatenation))
          (mv (fty::reserrf-push concatenation) input2 x2))
         ((unless (mbt (<= (len input2) (len input1))))
          (mv (fty::reserrf :impossible) input2 x2))
         ((mv trees input3 x3) (regex-parse-alternation-rest input2 x2))
         ((when (fty::reserrp trees))
          (mv (fty::reserrf-push trees) input3 x3)))
      (mv (cons (regex-cst nil (list bar) (list concatenation)) trees)
          input3
          x3))
    :measure (two-nats-measure (len input) 6))

  (define regex-parse-concatenation ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp)
                 (new-x booleanp))
    :short "Parse a @('concatenation')."
    (b* (((mv trees input1 x1) (regex-parse-items input x))
         ((when (fty::reserrp trees))
          (mv (fty::reserrf-push trees) input1 x1))
         ((mv ws input2) (regex-parse-in-mode ws input1 x1))
         ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2 x1)))
      (mv (regex-cst "concatenation" trees (list ws)) input2 x1))
    :measure (two-nats-measure (len input) 5))

  (define regex-parse-items ((input nat-listp) (x booleanp))
    :returns (mv (trees abnf::tree-list-resultp)
                 (rest-input nat-listp)
                 (new-x booleanp))
    :short "Parse a @('*( ws item )')."
    :long
    (xdoc::topstring
     (xdoc::p
      "The repetition stops, before the white space of the mode,
       when what follows that is a bar, a closing parenthesis
       or the end of the input.
       Anywhere else there must be an @('item')."))
    (b* (((mv ws input1) (regex-parse-in-mode ws input x))
         ((when (fty::reserrp ws))
          (mv (fty::reserrf-push ws) input1 (and x t)))
         ((when (or (not (consp input1))
                    (equal (car input1) (char-code #\|))
                    (equal (car input1) (char-code #\)))))
          (mv nil (nat-list-fix input) (and x t)))
         ((mv item input2 x2) (regex-parse-item input1 x))
         ((when (fty::reserrp item)) (mv (fty::reserrf-push item) input2 x2))
         ((unless (mbt (< (len input2) (len input))))
          (mv (fty::reserrf :impossible) input2 x2))
         ((mv trees input3 x3) (regex-parse-items input2 x2))
         ((when (fty::reserrp trees))
          (mv (fty::reserrf-push trees) input3 x3)))
      (mv (cons (regex-cst nil (list ws) (list item)) trees) input3 x3))
    :measure (two-nats-measure (len input) 4))

  (define regex-parse-item ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp)
                 (new-x booleanp))
    :short "Parse an @('item')."
    (b* (((mv flags input1) (regex-parse-in-mode set-flags input x))
         ((unless (fty::reserrp flags))
          (mv (regex-cst "item" (list flags))
              input1
              (regex-x-after-set-flags flags x)))
         ((mv repetition input2) (regex-parse-repetition input x))
         ((when (fty::reserrp repetition))
          (mv (fty::reserrf-push repetition) input2 (and x t))))
      (mv (regex-cst "item" (list repetition)) input2 (and x t)))
    :measure (two-nats-measure (len input) 3))

  (define regex-parse-repetition ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('repetition')."
    (b* (((mv atom input1) (regex-parse-atom input x))
         ((when (fty::reserrp atom)) (mv (fty::reserrf-push atom) input1))
         ((mv trees input2)
          (regex-parse-in-mode repetition-*-ws-repetition-operator
                               input1 x)))
      (mv (regex-cst "repetition" (list atom) trees) input2))
    :measure (two-nats-measure (len input) 2))

  (define regex-parse-atom ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse an @('atom')."
    (b* (((mv tree input1)
          (cond ((and (consp input)
                      (equal (car input) (char-code #\()))
                 (regex-parse-group input x))
                ((and (consp input)
                      (equal (car input) (char-code #\[)))
                 (regex-parse-class input x))
                (t (regex-parse-simple-atom input x))))
         ((when (fty::reserrp tree)) (mv (fty::reserrf-push tree) input1)))
      (mv (regex-cst "atom" (list tree)) input1))
    :measure (two-nats-measure (len input) 1))

  (define regex-parse-group ((input nat-listp) (x booleanp))
    :returns (mv (tree abnf::tree-resultp)
                 (rest-input nat-listp))
    :short "Parse a @('group')."
    :long
    (xdoc::topstring
     (xdoc::p
      "After the parenthesis and the white space of the mode,
       a question mark starts the second or the third alternative
       of the rule, according to what follows it.
       Without a question mark, the group is of the first alternative,
       and the white space is of its first concatenation.
       In the third alternative, the flags of the group
       give the state of the flag @('x') inside it."))
    (b* (((mv open input1) (abnf::parse-ichars "(" input))
         ((when (fty::reserrp open)) (mv (fty::reserrf-push open) input1))
         ((unless (mbt (< (len input1) (len input))))
          (mv (fty::reserrf :impossible) input1))
         ((mv ws input2) (regex-parse-in-mode ws input1 x))
         ((when (fty::reserrp ws)) (mv (fty::reserrf-push ws) input2))
         ((mv mark input3) (abnf::parse-ichars "?" input2))
         ((when (fty::reserrp mark))
          (b* (((mv alternation input4 &) (regex-parse-alternation input1 x))
               ((when (fty::reserrp alternation))
                (mv (fty::reserrf-push alternation) input4))
               ((mv close input5) (abnf::parse-ichars ")" input4))
               ((when (fty::reserrp close))
                (mv (fty::reserrf-push close) input5)))
            (mv (regex-cst "group" (list open) (list alternation) (list close))
                input5)))
         ((mv p input4) (regex-parse-off-option-p input3))
         ((when (fty::reserrp p)) (mv (fty::reserrf-push p) input4))
         ((mv less input5) (abnf::parse-ichars "<" input4))
         ((unless (fty::reserrp less))
          (b* (((mv name input6) (regex-parse-off-group-name input5))
               ((when (fty::reserrp name)) (mv (fty::reserrf-push name) input6))
               ((mv greater input7) (abnf::parse-ichars ">" input6))
               ((when (fty::reserrp greater))
                (mv (fty::reserrf-push greater) input7))
               ((mv alternation input8 &) (regex-parse-alternation input7 x))
               ((when (fty::reserrp alternation))
                (mv (fty::reserrf-push alternation) input8))
               ((mv close input9) (abnf::parse-ichars ")" input8))
               ((when (fty::reserrp close))
                (mv (fty::reserrf-push close) input9)))
            (mv (regex-cst "group"
                           (list open)
                           (list ws)
                           (list mark)
                           (list p)
                           (list less)
                           (list name)
                           (list greater)
                           (list alternation)
                           (list close))
                input9)))
         ((mv flags input4) (regex-parse-flags input3))
         ((when (fty::reserrp flags)) (mv (fty::reserrf-push flags) input4))
         ((mv colon input5) (abnf::parse-ichars ":" input4))
         ((when (fty::reserrp colon)) (mv (fty::reserrf-push colon) input5))
         ((mv alternation input6 &)
          (regex-parse-alternation
           input5
           (regex-x-after-flags (abnf::tree->string flags) x)))
         ((when (fty::reserrp alternation))
          (mv (fty::reserrf-push alternation) input6))
         ((mv close input7) (abnf::parse-ichars ")" input6))
         ((when (fty::reserrp close)) (mv (fty::reserrf-push close) input7)))
      (mv (regex-cst "group"
                     (list open)
                     (list ws)
                     (list mark)
                     (list flags)
                     (list colon)
                     (list alternation)
                     (list close))
          input7))
    :measure (two-nats-measure (len input) 0))

  :hints (("Goal" :in-theory (enable o< o-finp two-nats-measure)))
  :verify-guards nil
  ///

  (std::defret-mutual len-of-regex-parse-patterns
    (defret len-of-regex-parse-alternation-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-alternation input x)))))
      :fn regex-parse-alternation)
    (defret len-of-regex-parse-alternation-rest-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-alternation-rest input x)))))
      :fn regex-parse-alternation-rest)
    (defret len-of-regex-parse-concatenation-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-concatenation input x)))))
      :fn regex-parse-concatenation)
    (defret len-of-regex-parse-items-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-items input x)))))
      :fn regex-parse-items)
    (defret len-of-regex-parse-item-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
      :fn regex-parse-item)
    (defret len-of-regex-parse-repetition-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
      :fn regex-parse-repetition)
    (defret len-of-regex-parse-atom-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
      :fn regex-parse-atom)
    (defret len-of-regex-parse-group-<=
      (<= (len rest-input)
          (len input))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
      :fn regex-parse-group))

  (std::defret-mutual len-of-regex-parse-patterns-<
    (defret len-of-regex-parse-item-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
      :fn regex-parse-item)
    (defret len-of-regex-parse-repetition-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
      :fn regex-parse-repetition)
    (defret len-of-regex-parse-atom-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
      :fn regex-parse-atom)
    (defret len-of-regex-parse-group-<
      (implies (not (fty::reserrp tree))
               (< (len rest-input)
                  (len input)))
      :rule-classes :linear
      :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
      :fn regex-parse-group)
    :skip-others t)

  (verify-guards regex-parse-alternation))

;;;;;;;;;;;;;;;;;;;;

(define regex-parse-pattern ((input nat-listp))
  :returns (mv (tree abnf::tree-resultp)
               (rest-input nat-listp))
  :short "Parse a @('pattern') at the start of the input."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flag @('x') is off where a pattern starts."))
  (b* (((mv alternation rest &) (regex-parse-alternation input nil))
       ((when (fty::reserrp alternation))
        (mv (fty::reserrf-push alternation) rest)))
    (mv (regex-cst "pattern" (list alternation)) rest))
)

(define regex-parse ((text nat-listp))
  :returns (tree abnf::tree-resultp)
  :short "Parse a text as a pattern of the crate."
  :long
  (xdoc::topstring
   (xdoc::p
    "The text is given as its Unicode scalar values.
     The result is a tree of the rule @('pattern') of the grammar,
     or an error if the text is not all of a pattern."))
  (b* (((mv tree rest) (regex-parse-pattern text))
       ((when (fty::reserrp tree)) (fty::reserrf-push tree))
       ((when (consp rest)) (fty::reserrf (list :not-parsed rest))))
    tree)
)
