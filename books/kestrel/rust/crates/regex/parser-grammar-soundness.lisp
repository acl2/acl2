; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "parser-input-decomposition")

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-parser-grammar-soundness
  :parents (regex-parser)
  :short "Theorems that each function of the parser of the patterns
          of the crate @('regex') returns a tree of the grammar."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each function of the parser (see @(see regex-parser))
     that returns a tree returns one that matches,
     in the grammar (see @(see regex-grammar)),
     the rule, the group or the option that the function parses,
     and whose leaves are all terminals.
     Each function that returns a list of trees
     returns one that matches the repetition that it parses.
     So the tree that @(tsee regex-parse) returns for a text
     is a tree of the rule @('pattern'):
     this is the theorem @(tsee regex-cst-matchp-of-regex-parse).
     With the theorem on the characters of that tree
     (see @(see regex-parser-input-decomposition)),
     the tree is a parse tree of the text, as the ABNF library
     defines one (see @(tsee abnf::parse-treep)):
     this is the theorem @(tsee parse-treep-of-regex-parse).")
   (xdoc::p
    "The specification of the parser is that the tree of a text
     is a tree with the characters of the text
     of which @(tsee regex-pattern-tree-p) is true
     (see @(see regex-side-conditions)).
     That predicate has two parts:
     the tree is a tree of the rule @('pattern') of the grammar,
     and it meets the side conditions.
     The theorem here is the first part.
     That the tree that the parser returns meets the side conditions,
     and that no other tree of the text does, is not proved.")
   (xdoc::h3 "The lemmas of the functions")
   (xdoc::p
    "The lemma of a function @('f') that returns a tree
     is @('regex-cst-matchp-of-f'),
     and that of a function that returns a list of trees
     is @('regex-cst-list-rep-matchp-of-f').
     The conclusion of a lemma is what the predicate of its name
     is defined as, so that it rewrites:
     that the leaves of the tree are terminals,
     and that the tree matches its element of the grammar,
     or the list of trees its repetition.
     The lemmas of the functions that @(tsee abnf::defdefparse) generates
     are generated, from the element or the repetition
     that each function parses (see @(tsee regex-generated-parsers)).
     The lemmas of the functions that are written by hand
     are written by hand,
     and those of the two cliques are proved together,
     by the induction of the functions of the clique.
     All the lemmas are disabled.")
   (xdoc::p
    "The function @(tsee regex-parse-simple-atom) returns a tree
     of one of six rules.
     Its lemma says that the tree, alone,
     matches the alternatives of the rule @('atom').")
   (xdoc::h3 "Trees that match")
   (xdoc::p
    "The proofs build the match of a tree
     from the matches of the trees inside it.
     The rules for that are here:
     that a tree with the name of a rule matches the rule
     if its branches match the alternatives of the rule,
     the same for a group and for an option,
     and that the leaves of a tree are terminals
     if those of its branches are.
     They say nothing of this grammar,
     and neither do the lemmas of the four functions
     of the ABNF library that parse terminals
     (see @(see regex-parser-input-decomposition)).
     The element is a variable in these rules,
     with hypotheses on it that are computed,
     since in the proofs the element is a constant of the grammar."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error
                          abnf::not-reserrp-when-treep
                          abnf::not-reserrp-when-tree-listp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Trees that match.

(defruled tree-match-of-tree-nonleaf-when-rulename
  (implies (and (equal (abnf::element-kind element) :rulename)
                (equal rulename (abnf::element-rulename->get element))
                (abnf::tree-list-list-match-alternation-p
                 branches
                 (abnf::lookup-rulename rulename rules)
                 rules))
           (abnf::tree-match-element-p (abnf::tree-nonleaf rulename branches)
                                       element
                                       rules))
  :expand (abnf::tree-match-element-p
           (abnf::tree-nonleaf (abnf::element-rulename->get element)
                               branches)
           element
           rules))

(defruled tree-match-of-tree-nonleaf-when-group
  (implies (and (equal (abnf::element-kind element) :group)
                (abnf::tree-list-list-match-alternation-p
                 branches
                 (abnf::element-group->get element)
                 rules))
           (abnf::tree-match-element-p (abnf::tree-nonleaf nil branches)
                                       element
                                       rules))
  :expand (abnf::tree-match-element-p (abnf::tree-nonleaf nil branches)
                                      element
                                      rules))

(defruled tree-match-of-tree-nonleaf-when-option
  (implies (and (equal (abnf::element-kind element) :option)
                (or (abnf::tree-list-list-match-alternation-p
                     branches
                     (abnf::element-option->get element)
                     rules)
                    (not branches)))
           (abnf::tree-match-element-p (abnf::tree-nonleaf nil branches)
                                       element
                                       rules))
  :expand ((abnf::tree-match-element-p (abnf::tree-nonleaf nil branches)
                                       element
                                       rules)
           (abnf::tree-match-element-p '(:nonleaf nil nil)
                                       element
                                       rules)))

(defruled tree-terminatedp-of-tree-nonleaf
  (equal (abnf::tree-terminatedp (abnf::tree-nonleaf rulename? branches))
         (abnf::tree-list-list-terminatedp branches))
  :expand (abnf::tree-terminatedp (abnf::tree-nonleaf rulename? branches)))

(defruled tree-terminatedp-of-tree-leafterm
  (abnf::tree-terminatedp (abnf::tree-leafterm nats))
  :expand (abnf::tree-terminatedp (abnf::tree-leafterm nats)))

(defruled tree-list-terminatedp-of-cons
  (equal (abnf::tree-list-terminatedp (cons tree trees))
         (and (abnf::tree-terminatedp tree)
              (abnf::tree-list-terminatedp trees)))
  :expand (abnf::tree-list-terminatedp (cons tree trees)))

(defruled tree-list-list-terminatedp-of-cons
  (equal (abnf::tree-list-list-terminatedp (cons trees treess))
         (and (abnf::tree-list-terminatedp trees)
              (abnf::tree-list-list-terminatedp treess)))
  :expand (abnf::tree-list-list-terminatedp (cons trees treess)))

(local
 (in-theory
  (enable tree-match-of-tree-nonleaf-when-rulename
          tree-match-of-tree-nonleaf-when-group
          tree-match-of-tree-nonleaf-when-option
          tree-terminatedp-of-tree-nonleaf
          tree-terminatedp-of-tree-leafterm
          tree-list-terminatedp-of-cons
          tree-list-list-terminatedp-of-cons
          abnf::tree-list-match-repetition-p-of-1-repetition
          abnf::tree-list-match-repetition-p-of-1+-repetitions
          abnf::tree-list-match-repetition-p-of-0+-reps-when-consp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parsing functions of the ABNF library.

(defruled tree-terminatedp-of-parse-direct
  (b* (((mv tree &) (abnf::parse-direct nats input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :enable abnf::parse-direct)

(defruled tree-terminatedp-of-parse-range
  (b* (((mv tree &) (abnf::parse-range min max input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :enable abnf::parse-range)

(defruled tree-terminatedp-of-parse-ichars
  (b* (((mv tree &) (abnf::parse-ichars chars input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :enable abnf::parse-ichars)

(defruled tree-terminatedp-of-parse-schars
  (b* (((mv tree &) (abnf::parse-schars chars input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :enable abnf::parse-schars)

(defruled tree-match-of-parse-direct
  (b* (((mv tree &) (abnf::parse-direct nats input)))
    (implies (and (not (fty::reserrp tree))
                  (equal (abnf::element-kind element) :num-val)
                  (equal (abnf::num-val-kind
                          (abnf::element-num-val->get element))
                         :direct)
                  (equal (abnf::num-val-direct->get
                          (abnf::element-num-val->get element))
                         (nat-list-fix nats)))
             (abnf::tree-match-element-p tree element rules)))
  :enable (abnf::parse-direct
           abnf::tree-match-element-p
           abnf::tree-match-num-val-p
           nats-of-parse-direct-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled nats-of-parse-direct-aux
     (b* (((mv nats1 &) (abnf::parse-direct-aux nats input)))
       (implies (not (fty::reserrp nats1))
                (equal nats1 (nat-list-fix nats))))
     :induct t
     :enable (abnf::parse-direct-aux abnf::parse-next))))

(defruled tree-match-of-parse-range
  (b* (((mv tree &) (abnf::parse-range min max input)))
    (implies (and (not (fty::reserrp tree))
                  (equal (abnf::element-kind element) :num-val)
                  (not (equal (abnf::num-val-kind
                               (abnf::element-num-val->get element))
                              :direct))
                  (equal (abnf::num-val-range->min
                          (abnf::element-num-val->get element))
                         (nfix min))
                  (equal (abnf::num-val-range->max
                          (abnf::element-num-val->get element))
                         (nfix max)))
             (abnf::tree-match-element-p tree element rules)))
  :enable (abnf::parse-range
           abnf::parse-next
           abnf::tree-match-element-p
           abnf::tree-match-num-val-p))

(defruled tree-match-of-parse-ichars
  (b* (((mv tree &) (abnf::parse-ichars chars input)))
    (implies (and (not (fty::reserrp tree))
                  (equal (abnf::element-kind element) :char-val)
                  (equal (abnf::char-val-kind
                          (abnf::element-char-val->get element))
                         :insensitive)
                  (equal (abnf::char-val-insensitive->get
                          (abnf::element-char-val->get element))
                         (acl2::str-fix chars)))
             (abnf::tree-match-element-p tree element rules)))
  :enable (abnf::parse-ichars
           abnf::tree-match-element-p
           abnf::tree-match-char-val-p
           nats-of-parse-ichars-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled nats-of-parse-ichars-aux
     (b* (((mv nats &) (abnf::parse-ichars-aux chars input)))
       (implies (not (fty::reserrp nats))
                (abnf::nats-match-insensitive-chars-p nats chars)))
     :induct t
     :enable (abnf::parse-ichars-aux
              abnf::nats-match-insensitive-chars-p))))

(defruled tree-match-of-parse-schars
  (b* (((mv tree &) (abnf::parse-schars chars input)))
    (implies (and (not (fty::reserrp tree))
                  (equal (abnf::element-kind element) :char-val)
                  (not (equal (abnf::char-val-kind
                               (abnf::element-char-val->get element))
                              :insensitive))
                  (equal (abnf::char-val-sensitive->get
                          (abnf::element-char-val->get element))
                         (acl2::str-fix chars)))
             (abnf::tree-match-element-p tree element rules)))
  :enable (abnf::parse-schars
           abnf::tree-match-element-p
           abnf::tree-match-char-val-p
           nats-of-parse-schars-aux
           acl2::nat-listp-when-result-not-error)
  :prep-lemmas
  ((defruled nats-of-parse-schars-aux
     (b* (((mv nats &) (abnf::parse-schars-aux chars input)))
       (implies (not (fty::reserrp nats))
                (abnf::nats-match-sensitive-chars-p nats chars)))
     :induct t
     :enable (abnf::parse-schars-aux
              abnf::nats-match-sensitive-chars-p))))

(local (in-theory (enable tree-terminatedp-of-parse-direct
                          tree-terminatedp-of-parse-range
                          tree-terminatedp-of-parse-ichars
                          tree-terminatedp-of-parse-schars
                          tree-match-of-parse-direct
                          tree-match-of-parse-range
                          tree-match-of-parse-ichars
                          tree-match-of-parse-schars)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules whose alternatives are single terminals.

(defruled tree-terminatedp-of-regex-parse-terminals
  (b* (((mv tree &) (regex-parse-terminals alternation input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :induct t
  :enable regex-parse-terminals)

(defruled tree-match-of-regex-parse-terminals
  (b* (((mv tree &) (regex-parse-terminals alternation input)))
    (implies (and (not (fty::reserrp tree))
                  (regex-terminal-alternation-p alternation))
             (abnf::tree-list-list-match-alternation-p (list (list tree))
                                                       alternation
                                                       rules)))
  :induct t
  :enable (regex-parse-terminals nfix)
  :expand ((regex-terminal-alternation-p alternation)
           (:free (treess)
            (abnf::tree-list-list-match-alternation-p treess
                                                      alternation
                                                      rules))
           (:free (treess)
            (abnf::tree-list-list-match-concatenation-p treess
                                                        (car alternation)
                                                        rules))
           (:free (treess)
            (abnf::tree-list-list-match-concatenation-p
             treess
             (cdr (car alternation))
             rules))))

(defruled tree-terminatedp-of-regex-parse-terminal-rule
  (b* (((mv tree &) (regex-parse-terminal-rule name alternation input)))
    (implies (not (fty::reserrp tree))
             (abnf::tree-terminatedp tree)))
  :enable (regex-parse-terminal-rule
           tree-terminatedp-of-regex-parse-terminals))

(defruled tree-match-of-regex-parse-terminal-rule
  (b* (((mv tree &) (regex-parse-terminal-rule name alternation input)))
    (implies (and (not (fty::reserrp tree))
                  (regex-terminal-alternation-p alternation)
                  (equal (abnf::element-kind element) :rulename)
                  (equal (abnf::element-rulename->get element)
                         (abnf::rulename name))
                  (equal (abnf::lookup-rulename (abnf::rulename name) rules)
                         alternation))
             (abnf::tree-match-element-p tree element rules)))
  :enable (regex-parse-terminal-rule
           tree-match-of-regex-parse-terminals))

(local (in-theory (enable tree-terminatedp-of-regex-parse-terminal-rule
                          tree-match-of-regex-parse-terminal-rule)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions that are generated.

(define regex-grammar-soundness-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas of the generated functions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The entries are those of @(tsee regex-generated-parsers).
     For a function of a rule, of a group or of an option,
     the lemma says that, if the result is not an error,
     the leaves of the tree are terminals
     and the tree matches the element.
     For a function of a repetition,
     it says that the leaves of the trees are terminals
     and that the trees match the repetition;
     for a repetition of zero or more times,
     whose function is recursive and returns no error,
     the lemma has no hypothesis, and it is proved by induction.
     Each lemma is disabled, and it is enabled for the rest of this book."))
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       (what (third (car entries)))
       (name (packn-pos (list (if (member-eq kind '(:star :plus))
                                  'regex-cst-list-rep-matchp-of-
                                'regex-cst-matchp-of-)
                              function)
                        'rust))
       (event
        (case kind
          (:star
           `(defruled ,name
              (b* (((mv trees &) (,function input)))
                (and (abnf::tree-list-terminatedp trees)
                     (abnf::tree-list-match-repetition-p trees
                                                         ',what
                                                         *regex-grammar*)))
              :induct (,function input)
              :enable ,function))
          (:plus
           `(defruled ,name
              (b* (((mv trees &) (,function input)))
                (implies (not (fty::reserrp trees))
                         (and (abnf::tree-list-terminatedp trees)
                              (abnf::tree-list-match-repetition-p
                               trees
                               ',what
                               *regex-grammar*))))
              :enable ,function))
          (t
           `(defruled ,name
              (b* (((mv tree &) (,function input)))
                (implies (not (fty::reserrp tree))
                         (and (abnf::tree-terminatedp tree)
                              (abnf::tree-match-element-p tree
                                                          ',what
                                                          *regex-grammar*))))
              :enable ,function)))))
    (list* event
           `(local (in-theory (enable ,name)))
           (regex-grammar-soundness-events (cdr entries)))))

(make-event
 `(progn ,@(regex-grammar-soundness-events
            (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions that are written by hand.

(defsection regex-rule-constants
  :short "Macros for the parts of the rules of the grammar
          that the lemmas of the functions written by hand name."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each macro gives a part of the grammar as a quoted constant,
     as it is in the proofs:
     a rule as an element, the alternatives of a rule,
     and a repetition of the first alternative of a rule,
     by its position from 0.
     The two other macros are the conclusions of the lemmas:
     for a variable @('tree'), that its leaves are terminals
     and that it matches a rule;
     and for a variable @('trees'), the same for a repetition."))

  (defmacro regex-rule-element (name)
    `',(abnf::element-rulename (abnf::rulename name)))

  (defmacro regex-rule-alternation (name)
    `',(abnf::lookup-rulename (abnf::rulename name) *regex-grammar*))

  (defmacro regex-rule-repetition (name index)
    `',(nth index
            (car (abnf::lookup-rulename (abnf::rulename name)
                                        *regex-grammar*))))

  (defmacro regex-cst-matchp-conclusion (name)
    `(and (abnf::tree-terminatedp tree)
          (abnf::tree-match-element-p tree
                                      (regex-rule-element ,name)
                                      *regex-grammar*)))

  (defmacro regex-cst-list-rep-matchp-conclusion (name index)
    `(and (abnf::tree-list-terminatedp trees)
          (abnf::tree-list-match-repetition-p
           trees
           (regex-rule-repetition ,name ,index)
           *regex-grammar*))))

(defruled regex-cst-matchp-of-regex-parse-class-start
  (b* (((mv tree &) (regex-parse-class-start input x)))
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "class-start")))
  :enable regex-parse-class-start)

(defruled regex-cst-matchp-of-regex-parse-flags
  (b* (((mv tree &) (regex-parse-flags input)))
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "flags")))
  :enable regex-parse-flags)

(defruled regex-cst-list-list-alt-matchp-of-regex-parse-simple-atom
  (b* (((mv tree &) (regex-parse-simple-atom input x)))
    (implies (not (fty::reserrp tree))
             (and (abnf::tree-terminatedp tree)
                  (abnf::tree-list-list-match-alternation-p
                   (list (list tree))
                   (regex-rule-alternation "atom")
                   *regex-grammar*))))
  :enable regex-parse-simple-atom)

(local
 (in-theory
  (enable regex-cst-matchp-of-regex-parse-class-start
          regex-cst-matchp-of-regex-parse-flags
          regex-cst-list-list-alt-matchp-of-regex-parse-simple-atom)))

(std::defret-mutual regex-cst-matchp-of-regex-parse-classes
  (defret regex-cst-matchp-of-regex-parse-class
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "class"))
    :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
    :fn regex-parse-class)
  (defret regex-cst-matchp-of-regex-parse-class-set
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "class-set"))
    :hints ('(:expand ((:free (x) (regex-parse-class-set input x)))))
    :fn regex-parse-class-set)
  (defret regex-cst-list-rep-matchp-of-regex-parse-class-set-rest
    (implies (not (fty::reserrp trees))
             (regex-cst-list-rep-matchp-conclusion "class-set" 1))
    :hints ('(:expand ((:free (x) (regex-parse-class-set-rest input x)))))
    :fn regex-parse-class-set-rest)
  (defret regex-cst-matchp-of-regex-parse-class-union
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "class-union"))
    :hints ('(:expand ((:free (x) (regex-parse-class-union input x)))))
    :fn regex-parse-class-union)
  (defret regex-cst-list-rep-matchp-of-regex-parse-class-units
    (implies (not (fty::reserrp trees))
             (regex-cst-list-rep-matchp-conclusion "class-union" 0))
    :hints ('(:expand ((:free (x) (regex-parse-class-units input x)))))
    :fn regex-parse-class-units)
  (defret regex-cst-matchp-of-regex-parse-class-unit
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "class-unit"))
    :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))))
    :fn regex-parse-class-unit)
  :mutual-recursion regex-parse-classes)

;;;;;;;;;;;;;;;;;;;;

(std::defret-mutual regex-cst-matchp-of-regex-parse-patterns
  (defret regex-cst-matchp-of-regex-parse-alternation
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "alternation"))
    :hints ('(:expand ((:free (x) (regex-parse-alternation input x)))))
    :fn regex-parse-alternation)
  (defret regex-cst-list-rep-matchp-of-regex-parse-alternation-rest
    (implies (not (fty::reserrp trees))
             (regex-cst-list-rep-matchp-conclusion "alternation" 1))
    :hints ('(:expand ((:free (x) (regex-parse-alternation-rest input x)))))
    :fn regex-parse-alternation-rest)
  (defret regex-cst-matchp-of-regex-parse-concatenation
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "concatenation"))
    :hints ('(:expand ((:free (x) (regex-parse-concatenation input x)))))
    :fn regex-parse-concatenation)
  (defret regex-cst-list-rep-matchp-of-regex-parse-items
    (implies (not (fty::reserrp trees))
             (regex-cst-list-rep-matchp-conclusion "concatenation" 0))
    :hints ('(:expand ((:free (x) (regex-parse-items input x)))))
    :fn regex-parse-items)
  (defret regex-cst-matchp-of-regex-parse-item
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "item"))
    :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
    :fn regex-parse-item)
  (defret regex-cst-matchp-of-regex-parse-repetition
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "repetition"))
    :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
    :fn regex-parse-repetition)
  (defret regex-cst-matchp-of-regex-parse-atom
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "atom"))
    :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
    :fn regex-parse-atom)
  (defret regex-cst-matchp-of-regex-parse-group
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "group"))
    :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
    :fn regex-parse-group)
  :mutual-recursion regex-parse-patterns)

;;;;;;;;;;;;;;;;;;;;

(defruled regex-cst-matchp-of-regex-parse-pattern
  (b* (((mv tree &) (regex-parse-pattern input)))
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "pattern")))
  :enable regex-parse-pattern)

(in-theory (disable regex-cst-matchp-of-regex-parse-class
                    regex-cst-matchp-of-regex-parse-class-set
                    regex-cst-list-rep-matchp-of-regex-parse-class-set-rest
                    regex-cst-matchp-of-regex-parse-class-union
                    regex-cst-list-rep-matchp-of-regex-parse-class-units
                    regex-cst-matchp-of-regex-parse-class-unit
                    regex-cst-matchp-of-regex-parse-alternation
                    regex-cst-list-rep-matchp-of-regex-parse-alternation-rest
                    regex-cst-matchp-of-regex-parse-concatenation
                    regex-cst-list-rep-matchp-of-regex-parse-items
                    regex-cst-matchp-of-regex-parse-item
                    regex-cst-matchp-of-regex-parse-repetition
                    regex-cst-matchp-of-regex-parse-atom
                    regex-cst-matchp-of-regex-parse-group))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tree of a text.

(defruledl regex-cst-matchp-conclusion-of-regex-parse
  (b* ((tree (regex-parse text)))
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp-conclusion "pattern")))
  :enable (regex-parse
           regex-cst-matchp-of-regex-parse-pattern))

(defrule regex-cst-matchp-of-regex-parse
  :short "The tree that the parser returns for a text
          is a tree of the rule @('pattern') of the grammar."
  (b* ((tree (regex-parse text)))
    (implies (not (fty::reserrp tree))
             (regex-cst-matchp tree "pattern")))
  :enable (regex-cst-matchp$
           regex-cst-matchp-conclusion-of-regex-parse))

; The characters of a tree whose leaves are terminals are its string.

(defruledl tree->string-when-tree-terminatedp
  (implies (abnf::tree-terminatedp tree)
           (equal (abnf::tree->string tree)
                  (regex-tree-codes tree)))
  :enable (regex-tree-codes
           regex-string-codes-when-nat-listp))

(defrule tree->string-of-regex-parse
  :short "The string of the tree that the parser returns for a text
          is the text."
  (b* ((tree (regex-parse text)))
    (implies (not (fty::reserrp tree))
             (equal (abnf::tree->string tree)
                    (nat-list-fix text))))
  :enable (tree->string-when-tree-terminatedp
           regex-cst-matchp-conclusion-of-regex-parse))

(defrule parse-treep-of-regex-parse
  :short "The tree that the parser returns for a text
          is a parse tree of the text,
          for the rule @('pattern') of the grammar."
  (b* ((tree (regex-parse text)))
    (implies (not (fty::reserrp tree))
             (abnf::parse-treep tree
                                (nat-list-fix text)
                                (abnf::rulename "pattern")
                                *regex-grammar*)))
  :enable (abnf::parse-treep
           regex-cst-matchp-conclusion-of-regex-parse))
