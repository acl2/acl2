; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "parser")

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-parser-input-decomposition
  :parents (regex-parser)
  :short "Theorems that each function of the parser of the patterns
          of the crate @('regex') returns a tree of the input that it takes."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each function of the parser (see @(see regex-parser))
     takes an input and returns a tree, or a list of trees,
     and the rest of the input.
     If what it returns is not an error,
     the characters of the tree (see @(tsee regex-tree-codes)),
     followed by the rest of the input, are the input.
     So the tree that @(tsee regex-parse) returns for a text
     has the characters of the text:
     this is the theorem @(tsee regex-tree-codes-of-regex-parse).")
   (xdoc::p
    "The specification of the parser is that the tree of a text
     is a tree with the characters of the text
     of which @(tsee regex-pattern-tree-p) is true
     (see @(see regex-side-conditions)).
     The theorem here is the first part of it.
     That the tree is a tree of the grammar is another book
     (see @(see regex-parser-grammar-soundness)).
     That it meets the side conditions,
     and that no other tree of the text does, is not proved.")
   (xdoc::h3 "The lemmas of the functions")
   (xdoc::p
    "The lemma of a function @('f') is @('input-decomposition-of-f').
     The parser has "
    (xdoc::seetopic "regex-generated-parsers" "130 functions")
    " that @(tsee abnf::defdefparse) generates,
     and their lemmas are generated here,
     in the order in which the functions are defined:
     each is proved from the definition of its function
     and the lemmas before it.
     A generated function of a rule or of a group
     that returns an error returns its whole input as the rest,
     which is the lemma @('rest-input-of-f-when-error').
     The lemma of a repetition needs that one of its element:
     a repetition ends where its element returns an error,
     and returns the rest that came with the error.")
   (xdoc::p
    "The lemmas of the functions that are written by hand
     are written by hand.
     Those of the two cliques are proved together,
     by the induction of the functions of the clique.
     All the lemmas are disabled.")
   (xdoc::h3 "The parsing functions of the ABNF library")
   (xdoc::p
    "The terminals are parsed by the functions
     @(tsee abnf::parse-direct), @(tsee abnf::parse-range),
     @(tsee abnf::parse-ichars) and @(tsee abnf::parse-schars)
     of the ABNF library,
     which come with theorems on the length of the rest of the input.
     Their lemmas of this kind are here, under the same names,
     with the lemmas of the two functions of the parser
     for the rules whose alternatives are terminals."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error
                          abnf::not-reserrp-when-treep
                          abnf::not-reserrp-when-tree-listp
                          regex-tree-codes-of-tree-leafterm
                          regex-tree-codes-of-tree-nonleaf
                          regex-tree-list-codes-of-cons
                          regex-tree-list-list-codes-of-cons)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parsing functions of the ABNF library.

(defruled input-decomposition-of-parse-direct
  (b* (((mv tree rest-input) (abnf::parse-direct nats input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable (abnf::parse-direct
           input-decomposition-of-parse-direct-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled input-decomposition-of-parse-direct-aux
     (b* (((mv nats1 rest-input) (abnf::parse-direct-aux nats input)))
       (implies (not (fty::reserrp nats1))
                (equal (append nats1 rest-input)
                       (nat-list-fix input))))
     :induct t
     :enable (abnf::parse-direct-aux
              abnf::parse-next))))

(defruled input-decomposition-of-parse-range
  (b* (((mv tree rest-input) (abnf::parse-range min max input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable (abnf::parse-range
           abnf::parse-next))

(defruled input-decomposition-of-parse-ichars
  (b* (((mv tree rest-input) (abnf::parse-ichars chars input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable (abnf::parse-ichars
           input-decomposition-of-parse-ichars-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled input-decomposition-of-parse-ichars-aux
     (b* (((mv nats rest-input) (abnf::parse-ichars-aux chars input)))
       (implies (not (fty::reserrp nats))
                (equal (append nats rest-input)
                       (nat-list-fix input))))
     :induct t
     :enable (abnf::parse-ichars-aux
              abnf::parse-next))))

(defruled input-decomposition-of-parse-schars
  (b* (((mv tree rest-input) (abnf::parse-schars chars input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable (abnf::parse-schars
           input-decomposition-of-parse-schars-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled input-decomposition-of-parse-schars-aux
     (b* (((mv nats rest-input) (abnf::parse-schars-aux chars input)))
       (implies (not (fty::reserrp nats))
                (equal (append nats rest-input)
                       (nat-list-fix input))))
     :induct t
     :enable (abnf::parse-schars-aux
              abnf::parse-next))))

(local (in-theory (enable input-decomposition-of-parse-direct
                          input-decomposition-of-parse-range
                          input-decomposition-of-parse-ichars
                          input-decomposition-of-parse-schars)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules whose alternatives are single terminals.

(defruled input-decomposition-of-regex-parse-terminals
  (b* (((mv tree rest-input) (regex-parse-terminals alternation input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :induct t
  :enable regex-parse-terminals)

(defruled rest-input-of-regex-parse-terminals-when-error
  (b* (((mv tree rest-input) (regex-parse-terminals alternation input)))
    (implies (fty::reserrp tree)
             (equal rest-input
                    (nat-list-fix input))))
  :induct t
  :enable regex-parse-terminals)

(defruled input-decomposition-of-regex-parse-terminal-rule
  (b* (((mv tree rest-input)
        (regex-parse-terminal-rule name alternation input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable (regex-parse-terminal-rule
           input-decomposition-of-regex-parse-terminals))

(defruled rest-input-of-regex-parse-terminal-rule-when-error
  (b* (((mv tree rest-input)
        (regex-parse-terminal-rule name alternation input)))
    (implies (fty::reserrp tree)
             (equal rest-input
                    (nat-list-fix input))))
  :enable (regex-parse-terminal-rule
           rest-input-of-regex-parse-terminals-when-error))

(local (in-theory (enable input-decomposition-of-regex-parse-terminal-rule
                          rest-input-of-regex-parse-terminal-rule-when-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The two functions of the rule ws never return an error.
; The functions of the rule property-text, which are not generated,
; return the rest of their repetition if that of the rule ws is an error.

(defruled not-reserrp-of-regex-parse-off-ws
  (not (fty::reserrp (mv-nth 0 (regex-parse-off-ws input))))
  :enable regex-parse-off-ws)

(defruled not-reserrp-of-regex-parse-on-ws
  (not (fty::reserrp (mv-nth 0 (regex-parse-on-ws input))))
  :enable (regex-parse-on-ws
           abnf::not-reserrp-when-tree-list-listp))

(local (in-theory (enable not-reserrp-of-regex-parse-off-ws
                          not-reserrp-of-regex-parse-on-ws)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions that are generated.

(define regex-parser-rule-functions ((rules abnf::rulelistp)
                                     (prefix symbolp)
                                     (wrld plist-worldp))
  :mode :program
  :hooks nil
  :short "The functions of a family of the parser that parse a rule."
  :long
  (xdoc::topstring
   (xdoc::p
    "The name of the function of a rule is the prefix of the family
     and the name of the rule.
     The result has an entry for each rule of the list
     for which there is such a function:
     the function, the keyword @(':tree'),
     and the rule as an element of ABNF.
     A rule of several alternatives is several times in a grammar,
     and once in the result."))
  (b* (((when (endp rules)) nil)
       (name (abnf::rule->name (car rules)))
       (function (packn-pos (list prefix
                                  '-
                                  (str::upcase-string
                                   (abnf::rulename->get name)))
                            'rust))
       (rest (regex-parser-rule-functions (cdr rules) prefix wrld)))
    (if (and (function-symbolp function wrld)
             (not (assoc-eq function rest)))
        (cons (list function :tree (abnf::element-rulename name))
              rest)
      rest)))

;;;;;;;;;;;;;;;;;;;;

(define regex-parser-table-functions ((table alistp)
                                      (option booleanp)
                                      (wrld plist-worldp))
  :mode :program
  :hooks nil
  :short "The functions of a family of the parser
          that parse a group or an option."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table is the one that @(tsee abnf::defdefparse) keeps
     for the groups or for the options of the family,
     from each alternation to the name of its function.
     The result has an entry for each function that is defined:
     the function, the keyword @(':tree') or @(':option'),
     and the group or the option as an element of ABNF."))
  (b* (((when (endp table)) nil)
       (function (cdar table))
       (rest (regex-parser-table-functions (cdr table) option wrld)))
    (if (function-symbolp function wrld)
        (cons (if option
                  (list function :option (abnf::element-option (caar table)))
                (list function :tree (abnf::element-group (caar table))))
              rest)
      rest)))

;;;;;;;;;;;;;;;;;;;;

(define regex-parser-repetition-functions ((table alistp)
                                           (wrld plist-worldp))
  :mode :program
  :hooks nil
  :short "The functions of a family of the parser that parse a repetition."
  :long
  (xdoc::topstring
   (xdoc::p
    "The table is the one that @(tsee abnf::defdefparse) keeps
     for the repetitions of the family,
     from each repetition to the name of its function.
     The result has an entry for each function that is defined:
     the function, a keyword, and the repetition.
     The keyword is @(':star') for a repetition of zero or more times,
     whose function returns a list of trees and never an error,
     and @(':plus') for one of one or more times."))
  (b* (((when (endp table)) nil)
       (function (cdar table))
       (min (abnf::repeat-range->min
             (abnf::repetition->range (caar table))))
       (rest (regex-parser-repetition-functions (cdr table) wrld)))
    (if (function-symbolp function wrld)
        (cons (list function (if (equal min 0) :star :plus) (caar table))
              rest)
      rest)))

;;;;;;;;;;;;;;;;;;;;

(define regex-parser-functions-numbered ((entries true-listp)
                                         (wrld plist-worldp))
  :mode :program
  :hooks nil
  :short "Put before each entry of a function
          the number of the event that defines the function."
  (if (endp entries)
      nil
    (cons (cons (getpropc (car (car entries))
                          'acl2::absolute-event-number
                          0
                          wrld)
                (car entries))
          (regex-parser-functions-numbered (cdr entries) wrld))))

;;;;;;;;;;;;;;;;;;;;

(define regex-generated-parsers ((wrld plist-worldp))
  :mode :program
  :hooks nil
  :short "The functions of the parser that @(tsee abnf::defdefparse)
          generates, in the order in which they are defined."
  :long
  (xdoc::topstring
   (xdoc::p
    "They are the functions of the rules of the grammar,
     of the groups, of the options and of the repetitions,
     in each of the two families,
     one for where the flag @('x') is off and one for where it is on.
     The four functions of the rules @('ws') and @('property-text')
     are with them, though they are written by hand,
     since they have the names of functions of rules.
     Each entry is the function, a keyword for what it returns,
     and what it parses, as an element or as a repetition of ABNF."))
  (strip-cdrs
   (acl2::merge-sort-car-<
    (regex-parser-functions-numbered
     (append
      (regex-parser-rule-functions *regex-grammar* 'regex-parse-off wrld)
      (regex-parser-rule-functions *regex-grammar* 'regex-parse-on wrld)
      (regex-parser-table-functions *defparse-regex-off-group-table*
                                    nil wrld)
      (regex-parser-table-functions *defparse-regex-on-group-table*
                                    nil wrld)
      (regex-parser-table-functions *defparse-regex-off-option-table*
                                    t wrld)
      (regex-parser-table-functions *defparse-regex-on-option-table*
                                    t wrld)
      (regex-parser-repetition-functions
       *defparse-regex-off-repetition-table* wrld)
      (regex-parser-repetition-functions
       *defparse-regex-on-repetition-table* wrld))
     wrld))))

(assert-event (equal (len (regex-generated-parsers (w state))) 130))

;;;;;;;;;;;;;;;;;;;;

(define regex-input-decomposition-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas of the generated functions."
  :long
  (xdoc::topstring
   (xdoc::p
    "For a function of a rule or of a group,
     and for one of a repetition of one or more times,
     there are two lemmas: that the rest is the input
     if the result is an error,
     and that the characters of the result
     and the rest are the input if it is not.
     For a function of an option there is the second one.
     For a function of a repetition of zero or more times,
     which is recursive and returns no error,
     the lemma has no hypothesis, and it is proved by induction.
     Each lemma is disabled, and it is enabled for the rest of this book."))
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       (error-name
        (packn-pos (list 'rest-input-of- function '-when-error) 'rust))
       (name (packn-pos (list 'input-decomposition-of- function) 'rust))
       (error-events
        (and (member-eq kind '(:tree :plus))
             `((defruled ,error-name
                 (b* (((mv tree rest-input) (,function input)))
                   (implies (fty::reserrp tree)
                            (equal rest-input
                                   (nat-list-fix input))))
                 :enable ,function)
               (local (in-theory (enable ,error-name))))))
       (events
        (case kind
          (:star
           `((defruled ,name
               (b* (((mv trees rest-input) (,function input)))
                 (equal (append (regex-tree-list-codes trees) rest-input)
                        (nat-list-fix input)))
               :induct (,function input)
               :enable ,function)))
          (:plus
           `((defruled ,name
               (b* (((mv trees rest-input) (,function input)))
                 (implies (not (fty::reserrp trees))
                          (equal (append (regex-tree-list-codes trees)
                                         rest-input)
                                 (nat-list-fix input))))
               :enable ,function)))
          (t
           `((defruled ,name
               (b* (((mv tree rest-input) (,function input)))
                 (implies (not (fty::reserrp tree))
                          (equal (append (regex-tree-codes tree) rest-input)
                                 (nat-list-fix input))))
               :enable ,function))))))
    (append error-events
            events
            `((local (in-theory (enable ,name))))
            (regex-input-decomposition-events (cdr entries)))))

(make-event
 `(progn ,@(regex-input-decomposition-events
            (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions that are written by hand.

(defruled input-decomposition-of-regex-parse-class-start
  (b* (((mv tree rest-input) (regex-parse-class-start input x)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable regex-parse-class-start)

(defruled input-decomposition-of-regex-parse-flags
  (b* (((mv tree rest-input) (regex-parse-flags input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable regex-parse-flags)

(defruled input-decomposition-of-regex-parse-simple-atom
  (b* (((mv tree rest-input) (regex-parse-simple-atom input x)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable regex-parse-simple-atom)

(local (in-theory (enable input-decomposition-of-regex-parse-class-start
                          input-decomposition-of-regex-parse-flags
                          input-decomposition-of-regex-parse-simple-atom)))

;;;;;;;;;;;;;;;;;;;;

(std::defret-mutual input-decomposition-of-regex-parse-classes
  (defret input-decomposition-of-regex-parse-class
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
    :fn regex-parse-class)
  (defret input-decomposition-of-regex-parse-class-set
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class-set input x)))))
    :fn regex-parse-class-set)
  (defret input-decomposition-of-regex-parse-class-set-rest
    (implies (not (fty::reserrp trees))
             (equal (append (regex-tree-list-codes trees) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class-set-rest input x)))))
    :fn regex-parse-class-set-rest)
  (defret input-decomposition-of-regex-parse-class-union
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class-union input x)))))
    :fn regex-parse-class-union)
  (defret input-decomposition-of-regex-parse-class-units
    (implies (not (fty::reserrp trees))
             (equal (append (regex-tree-list-codes trees) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class-units input x)))))
    :fn regex-parse-class-units)
  (defret input-decomposition-of-regex-parse-class-unit
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))))
    :fn regex-parse-class-unit)
  :mutual-recursion regex-parse-classes)

;;;;;;;;;;;;;;;;;;;;

(std::defret-mutual input-decomposition-of-regex-parse-patterns
  (defret input-decomposition-of-regex-parse-alternation
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-alternation input x)))))
    :fn regex-parse-alternation)
  (defret input-decomposition-of-regex-parse-alternation-rest
    (implies (not (fty::reserrp trees))
             (equal (append (regex-tree-list-codes trees) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-alternation-rest input x)))))
    :fn regex-parse-alternation-rest)
  (defret input-decomposition-of-regex-parse-concatenation
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-concatenation input x)))))
    :fn regex-parse-concatenation)
  (defret input-decomposition-of-regex-parse-items
    (implies (not (fty::reserrp trees))
             (equal (append (regex-tree-list-codes trees) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-items input x)))))
    :fn regex-parse-items)
  (defret input-decomposition-of-regex-parse-item
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
    :fn regex-parse-item)
  (defret input-decomposition-of-regex-parse-repetition
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
    :fn regex-parse-repetition)
  (defret input-decomposition-of-regex-parse-atom
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
    :fn regex-parse-atom)
  (defret input-decomposition-of-regex-parse-group
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input)))
    :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
    :fn regex-parse-group)
  :mutual-recursion regex-parse-patterns)

;;;;;;;;;;;;;;;;;;;;

(defruled input-decomposition-of-regex-parse-pattern
  (b* (((mv tree rest-input) (regex-parse-pattern input)))
    (implies (not (fty::reserrp tree))
             (equal (append (regex-tree-codes tree) rest-input)
                    (nat-list-fix input))))
  :enable regex-parse-pattern)

(in-theory (disable input-decomposition-of-regex-parse-class
                    input-decomposition-of-regex-parse-class-set
                    input-decomposition-of-regex-parse-class-set-rest
                    input-decomposition-of-regex-parse-class-union
                    input-decomposition-of-regex-parse-class-units
                    input-decomposition-of-regex-parse-class-unit
                    input-decomposition-of-regex-parse-alternation
                    input-decomposition-of-regex-parse-alternation-rest
                    input-decomposition-of-regex-parse-concatenation
                    input-decomposition-of-regex-parse-items
                    input-decomposition-of-regex-parse-item
                    input-decomposition-of-regex-parse-repetition
                    input-decomposition-of-regex-parse-atom
                    input-decomposition-of-regex-parse-group))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tree of a text.  The lemma of the function regex-parse-pattern
; is used here from right to left: it gives the input
; as the characters of the tree and the rest, which is empty.

(defruledl input-of-regex-parse-pattern
  (b* (((mv tree rest-input) (regex-parse-pattern input)))
    (implies (not (fty::reserrp tree))
             (equal (nat-list-fix input)
                    (append (regex-tree-codes tree) rest-input))))
  :enable input-decomposition-of-regex-parse-pattern)

(defruledl append-of-regex-tree-codes-when-not-consp
  (implies (and (not (consp rest))
                (nat-listp rest))
           (equal (append (regex-tree-codes tree) rest)
                  (regex-tree-codes tree))))

(defrule regex-tree-codes-of-regex-parse
  :short "The characters of the tree that the parser returns for a text
          are the text."
  (b* ((tree (regex-parse text)))
    (implies (not (fty::reserrp tree))
             (equal (regex-tree-codes tree)
                    (nat-list-fix text))))
  :enable (regex-parse
           input-of-regex-parse-pattern
           append-of-regex-tree-codes-when-not-consp))
