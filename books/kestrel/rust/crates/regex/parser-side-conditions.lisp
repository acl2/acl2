; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "parser-postconditions")

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/last" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-parser-side-conditions
  :parents (regex-parser)
  :short "Theorems that the tree that each function of the parser
          of the patterns of the crate @('regex') returns
          meets the side conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "The specification of the parser (see @(see regex-parser))
     is that the tree of a text is a tree with the characters of the text
     of which @(tsee regex-pattern-tree-p) is true
     (see @(see regex-side-conditions)).
     That the tree that @(tsee regex-parse) returns has the characters
     of the text, and that it is a tree of the rule @('pattern')
     of the grammar, are theorems of two other books
     (see @(see regex-parser-input-decomposition)
     and @(see regex-parser-grammar-soundness)).
     The theorem here is that the tree meets the side conditions,
     and so that the predicate is true of it:
     @(tsee regex-pattern-tree-p-of-regex-parse).
     It has the hypothesis that the text is a list
     of Unicode scalar values
     (see @(see regex-parser-postconditions) for where that is needed).
     That no other tree of the text meets the side conditions
     is not proved.")
   (xdoc::h3 "The lemmas of the functions")
   (xdoc::p
    "The predicate of the side conditions
     (see @(tsee regex-side-conditions-p))
     takes a tree, the state of the flag @('x') where the tree starts
     and the text that comes after the tree,
     and it returns whether the conditions are met
     and the state of the flag after the tree.
     The lemma of a function @('f') that returns a tree
     is @('regex-side-conditions-p-of-f'):
     the predicate, on the tree and on the rest of the input of @('f'),
     returns true and the state of the flag after the tree.
     The lemma of a function that returns a list of trees
     is @('regex-side-conditions-list-p-of-f'),
     for the predicate on lists.")
   (xdoc::p
    "The lemmas of the functions that @(tsee abnf::defdefparse) generates
     are generated (see @(tsee regex-generated-parsers)).
     The lemma of a function of the family with the flag on
     is for the flag on.
     The lemma of a function of the other family is for the flag off,
     or for any state of the flag if the tree cannot have inside
     the rule @('ws') or a rule of one character that is not escaped:
     the parser calls those functions in both states.
     Which rules a tree can have inside is computed from the grammar.
     Three functions with the flag off, for white space and comments,
     have no lemma: the parser does not call them.
     A lemma has the hypothesis that the input is a list of scalar values
     if the tree can have a comment inside,
     and three have the hypothesis that the input does not start
     with white space or with a comment:
     those of the functions whose tree can start with a character
     that is not escaped.
     The lemmas of the functions that are written by hand
     are written by hand,
     and those of the two cliques are proved together,
     by the induction of the functions of the clique.
     All the lemmas are disabled.")
   (xdoc::h3 "The proofs")
   (xdoc::p
    "A proof opens the function and then the predicate on the tree
     that the function builds, with rules for the predicate
     on a tree that is built and on a list that starts with a tree.
     That leaves the conditions of the rule of the tree,
     and the predicate on the trees inside,
     each with the text that comes after it.
     That text is the characters of the trees that follow
     and then the rest of the input;
     the input decomposition of the functions that follow
     (see @(see regex-parser-input-decomposition))
     rewrites it to the rest of the input
     of the function that returned the tree,
     which is the form that the lemma of that function has.
     The conditions of the rules follow from where the functions stop
     (see @(see regex-parser-postconditions)).")
   (xdoc::p
    "For three rules the condition is on a tree with several parts,
     and a rule states it on the tree as the function builds it,
     from facts about the parts:
     for a comment, for the start of a class,
     and, by the definition of the condition, for an item of a class
     that a hyphen follows."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local (in-theory (enable abnf::treep-when-result-not-error
                          abnf::tree-listp-when-result-not-error
                          abnf::tree-list-listp-when-result-not-error
                          abnf::not-reserrp-when-treep
                          abnf::not-reserrp-when-tree-listp
                          abnf::not-reserrp-when-tree-list-listp
                          acl2::not-reserrp-when-natp
                          acl2::not-reserrp-when-nat-listp
                          acl2::natp-when-result-not-error
                          acl2::nat-listp-when-result-not-error)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The predicate on trees that are built, and on leaves.

(defruled regex-side-conditions-p-of-tree-leafterm
  (equal (regex-side-conditions-p (abnf::tree-leafterm nats) x after)
         (list t (and x t)))
  :expand (regex-side-conditions-p (abnf::tree-leafterm nats) x after))

(defruled regex-side-conditions-p-of-tree-nonleaf
  (equal (regex-side-conditions-p (abnf::tree-nonleaf rulename? branches)
                                  x
                                  after)
         (b* ((x (and x t))
              (tree (abnf::tree-nonleaf rulename? branches))
              ((unless (regex-rule-conditions-p tree x after)) (list nil x))
              ((mv yes/no new-x)
               (regex-side-conditions-list-list-p
                (abnf::tree-list-list-fix branches) x after))
              ((unless yes/no) (list nil x)))
           (cond ((regex-tree-rule-p tree "group") (list t x))
                 ((regex-tree-rule-p tree "set-flags")
                  (list t (regex-x-after-set-flags tree x)))
                 ((regex-tree-rule-p tree "flags")
                  (list t (regex-x-after-flags (regex-tree-codes tree) x)))
                 (t (list t new-x)))))
  :expand (regex-side-conditions-p (abnf::tree-nonleaf rulename? branches)
                                   x
                                   after))

(defruled regex-side-conditions-list-p-of-nil
  (equal (regex-side-conditions-list-p nil x after)
         (list t (and x t)))
  :expand (regex-side-conditions-list-p nil x after))

(defruled regex-side-conditions-list-p-of-cons
  (equal (regex-side-conditions-list-p (cons tree trees) x after)
         (b* ((x (and x t))
              ((mv yes/no x1)
               (regex-side-conditions-p
                tree
                x
                (append (regex-tree-list-codes trees) (nat-list-fix after))))
              ((unless yes/no) (list nil x)))
           (regex-side-conditions-list-p trees x1 after)))
  :expand (regex-side-conditions-list-p (cons tree trees) x after))

(defruled regex-side-conditions-list-list-p-of-nil
  (equal (regex-side-conditions-list-list-p nil x after)
         (list t (and x t)))
  :expand (regex-side-conditions-list-list-p nil x after))

(defruled regex-side-conditions-list-list-p-of-cons
  (equal (regex-side-conditions-list-list-p (cons trees treess) x after)
         (b* ((x (and x t))
              ((mv yes/no x1)
               (regex-side-conditions-list-p
                trees
                x
                (append (regex-tree-list-list-codes treess)
                        (nat-list-fix after))))
              ((unless yes/no) (list nil x)))
           (regex-side-conditions-list-list-p treess x1 after)))
  :expand (regex-side-conditions-list-list-p (cons trees treess) x after))

(defruled regex-side-conditions-p-when-leafterm
  (implies (equal (abnf::tree-kind tree) :leafterm)
           (equal (regex-side-conditions-p tree x after)
                  (list t (and x t))))
  :expand (regex-side-conditions-p tree x after))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lemmas of the earlier books.

(make-event
 `(local (in-theory (enable ,@(regex-generated-lemma-names
                               (regex-generated-parsers (w state)))))))

(make-event
 (b* ((entries (regex-generated-parsers (w state))))
   `(local
     (in-theory
      (enable
       ,@(regex-family-names 'regex-tree-rule-p-of- '|| '(:tree :option)
                             entries)
       ,@(regex-family-names 'scalar-value-listp-of-rest-of- '||
                             '(:tree :option :star :plus)
                             entries)
       ,@(regex-family-names 'not-reserrp-of- '|| '(:option) entries)
       ,@(regex-family-names 'end-of- '|| '(:star) entries))))))

(local
 (in-theory
  (enable
   input-decomposition-of-regex-parse-terminal-rule
   rest-input-of-regex-parse-terminal-rule-when-error
   tree-terminatedp-of-regex-parse-terminal-rule
   tree-match-of-regex-parse-terminal-rule
   input-decomposition-of-parse-direct
   input-decomposition-of-parse-range
   input-decomposition-of-parse-ichars
   input-decomposition-of-parse-schars
   regex-tree-codes-of-parse-direct
   regex-tree-codes-of-parse-range
   regex-tree-codes-of-parse-ichars
   regex-tree-codes-of-parse-schars
   not-reserrp-of-regex-parse-off-ws
   not-reserrp-of-regex-parse-on-ws
   regex-tree-codes-of-tree-leafterm
   regex-tree-codes-of-tree-nonleaf
   regex-tree-list-codes-of-cons
   regex-tree-list-list-codes-of-cons
   regex-tree-rule-p-of-tree-leafterm
   regex-tree-rule-p-of-tree-nonleaf
   regex-tree-part-of-tree-nonleaf
   regex-side-conditions-p-of-tree-leafterm
   regex-side-conditions-p-of-tree-nonleaf
   regex-side-conditions-list-p-of-nil
   regex-side-conditions-list-p-of-cons
   regex-side-conditions-list-list-p-of-nil
   regex-side-conditions-list-list-p-of-cons
   tree-kind-of-parse-direct
   tree-kind-of-parse-range
   tree-kind-of-parse-ichars
   tree-kind-of-parse-schars
   regex-tree-rule-p-when-leafterm
   regex-side-conditions-p-when-leafterm
   regex-tree-rule-p-of-regex-parse-terminal-rule
   scalar-value-listp-of-rest-of-parse-direct
   scalar-value-listp-of-rest-of-parse-range
   scalar-value-listp-of-rest-of-parse-ichars
   scalar-value-listp-of-rest-of-parse-schars
   scalar-value-listp-of-rest-of-regex-parse-terminal-rule)))

(local
 (in-theory
  (enable
   scalar-value-listp-of-rest-of-regex-parse-class-start
   scalar-value-listp-of-rest-of-regex-parse-flags
   scalar-value-listp-of-rest-of-regex-parse-simple-atom
   scalar-value-listp-of-rest-of-regex-parse-class
   scalar-value-listp-of-rest-of-regex-parse-class-set
   scalar-value-listp-of-rest-of-regex-parse-class-set-rest
   scalar-value-listp-of-rest-of-regex-parse-class-union
   scalar-value-listp-of-rest-of-regex-parse-class-units
   scalar-value-listp-of-rest-of-regex-parse-class-unit
   scalar-value-listp-of-rest-of-regex-parse-alternation
   scalar-value-listp-of-rest-of-regex-parse-alternation-rest
   scalar-value-listp-of-rest-of-regex-parse-concatenation
   scalar-value-listp-of-rest-of-regex-parse-items
   scalar-value-listp-of-rest-of-regex-parse-item
   scalar-value-listp-of-rest-of-regex-parse-repetition
   scalar-value-listp-of-rest-of-regex-parse-atom
   scalar-value-listp-of-rest-of-regex-parse-group)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; More rules for the conditions on trees that are built.

(defruled regex-unit-with-ws-p-of-tree-nonleaf
  (equal (regex-unit-with-ws-p (abnf::tree-nonleaf rulename? branches))
         (b* ((units (abnf::tree-list-fix
                      (car (abnf::tree-list-list-fix branches)))))
           (and (not (abnf::rulename-option-fix rulename?))
                (consp units)
                (regex-tree-rule-p (car units) "class-unit"))))
  :enable (regex-unit-with-ws-p
           regex-tree-part))

(defruled regex-ws-start-p-when-not-consp
  (implies (not (consp text))
           (not (regex-ws-start-p text)))
  :enable regex-ws-start-p)

(defruled regex-ws-start-p-of-append
  (equal (regex-ws-start-p (append text1 text2))
         (if (consp text1)
             (regex-ws-start-p text1)
           (regex-ws-start-p text2)))
  :enable regex-ws-start-p)

(defruled regex-side-conditions-p-of-empty-option
  (equal (regex-side-conditions-p '(:nonleaf nil nil) x after)
         (list t (and x t)))
  :enable (regex-rule-conditions-p
           regex-tree-rule-p
           regex-unit-with-ws-p
           regex-tree-part)
  :expand ((regex-side-conditions-p '(:nonleaf nil nil) x after)
           (:free (x) (regex-side-conditions-list-list-p nil x after))))

(defruled regex-side-conditions-p-of-empty-ws
  (equal (regex-side-conditions-p '(:nonleaf (:rulename "ws") (nil))
                                  nil
                                  after)
         (list t nil))
  :enable (regex-rule-conditions-p
           regex-ws-condition-p
           regex-tree-rule-p)
  :expand ((regex-side-conditions-p '(:nonleaf (:rulename "ws") (nil))
                                    nil
                                    after)
           (:free (after) (regex-side-conditions-list-list-p '(nil) nil after))
           (:free (after) (regex-side-conditions-list-list-p nil nil after))
           (:free (after) (regex-side-conditions-list-p nil nil after))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The leaf of a terminal rule.

(defruled tree-kind-of-regex-parse-terminals
  (b* (((mv tree &) (regex-parse-terminals alternation input)))
    (implies (not (fty::reserrp tree))
             (equal (abnf::tree-kind tree) :leafterm)))
  :induct t
  :enable regex-parse-terminals)

(defruled regex-ws-start-p-of-regex-tree-codes-of-regex-parse-terminals
  (b* (((mv tree &) (regex-parse-terminals alternation input)))
    (implies (and (not (fty::reserrp tree))
                  (not (regex-ws-start-p input)))
             (not (regex-ws-start-p (regex-tree-codes tree)))))
  :enable (regex-ws-start-p-when-not-consp
           regex-ws-start-p-of-append
           regex-ws-start-p-of-input-of-regex-parse-terminals)
  :prep-lemmas
  ((defruled regex-ws-start-p-of-input-of-regex-parse-terminals
     (b* (((mv tree rest-input) (regex-parse-terminals alternation input)))
       (implies (not (fty::reserrp tree))
                (equal (regex-ws-start-p input)
                       (regex-ws-start-p
                        (append (regex-tree-codes tree) rest-input)))))
     :enable input-decomposition-of-regex-parse-terminals)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the tree of a terminal rule.

(defruled regex-side-conditions-p-of-regex-parse-terminal-rule
  (b* (((mv tree &) (regex-parse-terminal-rule name alternation input)))
    (implies (and (not (fty::reserrp tree))
                  (not (member-equal (acl2::str-fix name)
                                     '("ws" "sp" "comment" "repetition"
                                       "class" "class-unit" "group"
                                       "set-flags" "flags")))
                  (or (not x)
                      (not (member-equal (acl2::str-fix name)
                                         '("literal" "class-literal"
                                           "range-end-literal"
                                           "one-letter-name"
                                           "property-character")))
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x after)
                    (list t (and x t)))))
  :enable (regex-parse-terminal-rule
           regex-rule-conditions-p
           regex-bare-condition-p
           regex-unit-with-ws-p-of-tree-nonleaf
           tree-kind-of-regex-parse-terminals
           regex-ws-start-p-of-regex-tree-codes-of-regex-parse-terminals
           regex-ws-start-p-of-append
           abnf::equal-of-rulename))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

(defruled regex-comment-condition-p-of-tree-nonleaf
  (implies (regex-comment-condition-p tree3 after)
           (regex-comment-condition-p
            (abnf::tree-nonleaf rulename?
                                (list trees1 trees2 (list tree3)))
            after))
  :enable regex-comment-condition-p)

(defruled regex-comment-condition-p-of-regex-parse-on-option-line-feed
  (b* (((mv tree rest-input) (regex-parse-on-option-line-feed input)))
    (implies (and (fty::reserrp
                   (mv-nth 0 (regex-parse-on-not-line-feed input)))
                  (unicode::scalar-value-listp input))
             (regex-comment-condition-p tree rest-input)))
  :enable (regex-comment-condition-p
           regex-tree-codes-of-regex-parse-on-option-line-feed
           rest-of-regex-parse-on-option-line-feed
           regex-parse-on-not-line-feed-when-not-parsed
           unicode::nat-listp-when-code-point-listp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules that the tree of a function can have inside.

; The names of the rules in an element, in an alternation
; and in a concatenation of the grammar; then the names of the rules
; that can be reached from some names; then those of the element
; or of the repetition of a generated function.

(mutual-recursion
 (defun regex-rules-in-element (element)
   (declare (xargs :mode :program))
   (abnf::element-case
    element
    :rulename (list (abnf::rulename->get element.get))
    :group (regex-rules-in-alternation element.get)
    :option (regex-rules-in-alternation element.get)
    :char-val nil
    :num-val nil
    :prose-val nil))
 (defun regex-rules-in-alternation (alternation)
   (declare (xargs :mode :program))
   (if (endp alternation)
       nil
     (append (regex-rules-in-concatenation (car alternation))
             (regex-rules-in-alternation (cdr alternation)))))
 (defun regex-rules-in-concatenation (concatenation)
   (declare (xargs :mode :program))
   (if (endp concatenation)
       nil
     (append (regex-rules-in-element
              (abnf::repetition->element (car concatenation)))
             (regex-rules-in-concatenation (cdr concatenation))))))

(defun regex-rules-reached (todo done)
  (declare (xargs :mode :program))
  (cond ((endp todo) done)
        ((member-equal (car todo) done)
         (regex-rules-reached (cdr todo) done))
        (t (regex-rules-reached
            (append (regex-rules-in-alternation
                     (abnf::lookup-rulename (abnf::rulename (car todo))
                                            *regex-grammar*))
                    (cdr todo))
            (cons (car todo) done)))))

(defun regex-rules-of-entry (entry)
  (declare (xargs :mode :program))
  (regex-rules-reached
   (regex-rules-in-element (if (member-eq (second entry) '(:star :plus))
                               (abnf::repetition->element (third entry))
                             (third entry)))
   nil))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the trees of the generated functions.

; The parser does not call these three functions:
; with the flag x off, the function of the rule ws takes nothing.

(defconst *regex-functions-not-called*
  '(regex-parse-off-comment
    regex-parse-off-group-white-space-or-comment
    regex-parse-off-repetition-*-white-space-or-comment))

; The tree of each of these three functions can start with a character
; that is not escaped.  With the flag x on, the parser calls them
; where the input does not start with white space or with a comment.

(defconst *regex-functions-after-ws*
  '(regex-parse-on-class-item
    regex-parse-on-range-end
    regex-parse-on-group-property-name))

(define regex-side-conditions-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas that the trees of the generated functions
          meet the side conditions."
  (b* (((when (endp entries)) nil)
       (entry (car entries))
       (function (first entry))
       (kind (second entry))
       ((when (member-eq function *regex-functions-not-called*))
        (regex-side-conditions-events (cdr entries)))
       (on (regex-parser-on-p function))
       (rules (regex-rules-of-entry entry))
       (any-x (and (not on)
                   (not (intersection-equal
                         rules
                         '("ws" "literal" "class-literal"
                           "range-end-literal" "one-letter-name"
                           "property-character")))))
       (x (cond (on t) (any-x 'x) (t nil)))
       (set-flags (equal (third entry)
                         (abnf::element-rulename
                          (abnf::rulename "set-flags"))))
       (new-x (cond (set-flags `(regex-x-after-set-flags tree ,x))
                    (on t)
                    (any-x '(and x t))
                    (t nil)))
       (list (member-eq kind '(:star :plus)))
       (name (packn-pos (list (if list
                                  'regex-side-conditions-list-p-of-
                                'regex-side-conditions-p-of-)
                              function)
                        'rust))
       (hyps (append (and (not (eq kind :star))
                          `((not (fty::reserrp ,(if list 'trees 'tree)))))
                     (and on
                          (member-equal "comment" rules)
                          '((unicode::scalar-value-listp input)))
                     (and (member-eq function *regex-functions-after-ws*)
                          '((not (regex-ws-start-p input))))))
       (conclusion
        (if list
            `(equal (regex-side-conditions-list-p trees ,x rest-input)
                    (list t ,new-x))
          `(equal (regex-side-conditions-p tree ,x rest-input)
                  (list t ,new-x)))))
    (list* `(defruled ,name
              (b* (((mv ,(if list 'trees 'tree) rest-input)
                    (,function input)))
                ,(cond ((not hyps) conclusion)
                       ((cdr hyps) `(implies (and ,@hyps) ,conclusion))
                       (t `(implies ,(car hyps) ,conclusion))))
              ,@(and (eq kind :star) `(:induct (,function input)))
              :enable ,function)
           `(local (in-theory (enable ,name)))
           (regex-side-conditions-events (cdr entries)))))

(local
 (in-theory
  (enable
   regex-rule-conditions-p
   regex-ws-condition-p
   regex-unit-with-ws-p-of-tree-nonleaf
   regex-side-conditions-p-of-empty-option
   regex-side-conditions-p-of-empty-ws
   regex-side-conditions-p-of-regex-parse-terminal-rule
   regex-ws-start-p-of-regex-parse-on-repetition-*-white-space-or-comment
   regex-ws-start-p-of-regex-parse-on-ws
   regex-sp-condition-p-of-regex-parse-on-repetition-*-white-space
   regex-sp-condition-p-of-regex-parse-off-repetition-*-white-space
   regex-comment-condition-p-of-tree-nonleaf
   regex-comment-condition-p-of-regex-parse-on-option-line-feed)))

(make-event
 `(progn ,@(regex-side-conditions-events
            (regex-generated-parsers (w state)))))

(define regex-entries-called ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The generated functions that have a lemma on the side conditions."
  (cond ((endp entries) nil)
        ((member-eq (first (car entries)) *regex-functions-not-called*)
         (regex-entries-called (cdr entries)))
        (t (cons (car entries) (regex-entries-called (cdr entries))))))

(make-event
 (b* ((entries (regex-entries-called (regex-generated-parsers (w state)))))
   `(local
     (in-theory
      (enable
       ,@(regex-family-names 'regex-side-conditions-p-of- '||
                             '(:tree :option)
                             entries)
       ,@(regex-family-names 'regex-side-conditions-list-p-of- '||
                             '(:star :plus)
                             entries))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The three functions before the cliques.

(defruled regex-side-conditions-p-of-regex-parse-class-start
  (b* (((mv tree rest-input) (regex-parse-class-start input x)))
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x))))
  :enable regex-parse-class-start)

(defruled regex-side-conditions-p-of-regex-parse-flags
  (b* (((mv tree rest-input) (regex-parse-flags input)))
    (implies (not (fty::reserrp tree))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t (regex-x-after-flags (regex-tree-codes tree)
                                                 x)))))
  :enable regex-parse-flags)

(defruled regex-side-conditions-p-of-regex-parse-simple-atom
  (b* (((mv tree rest-input) (regex-parse-simple-atom input x)))
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x))))
  :enable regex-parse-simple-atom)

(local (in-theory (enable regex-side-conditions-p-of-regex-parse-class-start
                          regex-side-conditions-p-of-regex-parse-flags
                          regex-side-conditions-p-of-regex-parse-simple-atom
                          input-decomposition-of-regex-parse-class-start
                          input-decomposition-of-regex-parse-flags
                          input-decomposition-of-regex-parse-simple-atom
                          input-decomposition-of-regex-parse-class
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
                          input-decomposition-of-regex-parse-group)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The start of a class.

(defruled regex-class-start-condition-p-of-tree-nonleaf
  (b* (((mv start input4) (regex-parse-class-start input3 x))
       ((mv set input5) (regex-parse-class-set input4 x))
       ((mv close &) (abnf::parse-ichars "]" input5)))
    (implies (and (not (fty::reserrp start))
                  (not (fty::reserrp set))
                  (not (fty::reserrp close))
                  (nat-listp input3)
                  (or (consp (regex-tree-codes caret))
                      (not (equal (car input3) (char-code #\^)))))
             (regex-class-start-condition-p
              (abnf::tree-nonleaf
               rulename?
               (list trees0
                     trees1
                     (list (abnf::tree-nonleaf rulename1?
                                               (list (list caret))))
                     (list start)
                     (list set)
                     trees5)))))
  :cases ((consp (regex-tree-codes
                  (mv-nth 0 (regex-parse-class-start input3 x)))))
  :enable (regex-class-start-condition-p
           car-of-regex-tree-codes-of-regex-parse-class-start
           rest-of-regex-parse-class-start-when-no-codes
           car-of-regex-tree-codes-of-regex-parse-class-set
           rest-of-regex-parse-class-set-when-no-codes
           consp-of-regex-tree-codes-of-regex-parse-class-start
           car-of-rest-of-regex-parse-class-start
           car-of-input-of-regex-parse-class-start-when-no-codes
           reserrp-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the trees of the functions for classes.

(local (in-theory (enable unicode::nat-listp-when-code-point-listp)))

(local
 (in-theory
  (enable regex-class-start-condition-p-of-tree-nonleaf
          car-of-rest-of-regex-parse-on-option-caret-ws
          car-of-rest-of-regex-parse-off-option-caret-ws
          regex-ws-start-p-of-rest-of-regex-parse-on-option-caret-ws
          regex-ws-start-p-of-rest-of-regex-parse-class-start
          regex-class-operator-start-p-when-not-parsed
          regex-tree-rule-p-of-regex-parse-class
          regex-tree-rule-p-of-regex-parse-class-unit
          regex-range-stop-p-after-regex-parse-class-unit-on
          regex-range-stop-p-after-regex-parse-class-unit-off
          regex-ascii-class-text-p-of-regex-parse-class
          regex-item-condition-p
          regex-class-operator-condition-p
          regex-ascii-class-condition-p
          regex-range-condition-p)))

(std::defret-mutual regex-side-conditions-p-of-regex-parse-classes
  (defret regex-side-conditions-p-of-regex-parse-class
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
    :fn regex-parse-class)
  (defret regex-side-conditions-p-of-regex-parse-class-set
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class-set input x)))))
    :fn regex-parse-class-set)
  (defret regex-side-conditions-list-p-of-regex-parse-class-set-rest
    (implies (and (not (fty::reserrp trees))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-list-p trees x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class-set-rest input x)))))
    :fn regex-parse-class-set-rest)
  (defret regex-side-conditions-p-of-regex-parse-class-union
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class-union input x)))))
    :fn regex-parse-class-union)
  (defret regex-side-conditions-list-p-of-regex-parse-class-units
    (implies (and (not (fty::reserrp trees))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-list-p trees x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class-units input x)))))
    :fn regex-parse-class-units)
  (defret regex-side-conditions-p-of-regex-parse-class-unit
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input)))
                  (not (regex-class-operator-start-p input)))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))
              :in-theory (enable regex-range-stop-p)))
    :fn regex-parse-class-unit)
  :mutual-recursion regex-parse-classes)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions on the trees of the functions for patterns.

(defrulel booleanp-of-new-x-of-regex-parse-alternation
  (booleanp (mv-nth 2 (regex-parse-alternation input x)))
  :rule-classes :type-prescription
  :enable return-type-of-regex-parse-alternation.new-x)

(defrulel booleanp-of-new-x-of-regex-parse-alternation-rest
  (booleanp (mv-nth 2 (regex-parse-alternation-rest input x)))
  :rule-classes :type-prescription
  :enable return-type-of-regex-parse-alternation-rest.new-x)

(defrulel booleanp-of-new-x-of-regex-parse-concatenation
  (booleanp (mv-nth 2 (regex-parse-concatenation input x)))
  :rule-classes :type-prescription
  :enable return-type-of-regex-parse-concatenation.new-x)

(defrulel booleanp-of-new-x-of-regex-parse-items
  (booleanp (mv-nth 2 (regex-parse-items input x)))
  :rule-classes :type-prescription
  :enable return-type-of-regex-parse-items.new-x)

(defrulel booleanp-of-new-x-of-regex-parse-item
  (booleanp (mv-nth 2 (regex-parse-item input x)))
  :rule-classes :type-prescription
  :enable return-type-of-regex-parse-item.new-x)

(local
 (in-theory
  (enable
   regex-lazy-condition-p-of-regex-parse-on-operators
   regex-lazy-condition-p-of-regex-parse-off-operators)))

(std::defret-mutual regex-side-conditions-p-of-regex-parse-patterns
  (defret regex-side-conditions-p-of-regex-parse-alternation
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t new-x)))
    :hints ('(:expand ((:free (x) (regex-parse-alternation input x)))))
    :fn regex-parse-alternation)
  (defret regex-side-conditions-list-p-of-regex-parse-alternation-rest
    (implies (and (not (fty::reserrp trees))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-list-p trees x rest-input)
                    (list t new-x)))
    :hints ('(:expand ((:free (x) (regex-parse-alternation-rest input x)))))
    :fn regex-parse-alternation-rest)
  (defret regex-side-conditions-p-of-regex-parse-concatenation
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t new-x)))
    :hints ('(:expand ((:free (x) (regex-parse-concatenation input x)))))
    :fn regex-parse-concatenation)
  (defret regex-side-conditions-list-p-of-regex-parse-items
    (implies (and (not (fty::reserrp trees))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-list-p trees x rest-input)
                    (list t new-x)))
    :hints ('(:expand ((:free (x) (regex-parse-items input x)))))
    :fn regex-parse-items)
  (defret regex-side-conditions-p-of-regex-parse-item
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t new-x)))
    :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
    :fn regex-parse-item)
  (defret regex-side-conditions-p-of-regex-parse-repetition
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
    :fn regex-parse-repetition)
  (defret regex-side-conditions-p-of-regex-parse-atom
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (or (not x)
                      (not (regex-ws-start-p input))))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
    :fn regex-parse-atom)
  (defret regex-side-conditions-p-of-regex-parse-group
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input))
             (equal (regex-side-conditions-p tree x rest-input)
                    (list t x)))
    :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
    :fn regex-parse-group)
  :mutual-recursion regex-parse-patterns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The tree of a text.

(defruledl true-listp-when-nat-listp
  (implies (nat-listp x)
           (true-listp x))
  :induct t
  :enable nat-listp)

(defrulel true-listp-of-rest-of-regex-parse-alternation
  (true-listp (mv-nth 1 (regex-parse-alternation input x)))
  :rule-classes :type-prescription
  :enable true-listp-when-nat-listp)

(defruled regex-side-conditions-p-of-regex-parse-alternation-when-after
  (b* (((mv tree rest-input new-x) (regex-parse-alternation input x)))
    (implies (and (not (fty::reserrp tree))
                  (booleanp x)
                  (unicode::scalar-value-listp input)
                  (equal after rest-input))
             (equal (regex-side-conditions-p tree x after)
                    (list t new-x)))))

(defruled regex-side-conditions-p-of-regex-parse-pattern
  (b* (((mv tree rest-input) (regex-parse-pattern input)))
    (implies (and (not (fty::reserrp tree))
                  (unicode::scalar-value-listp input)
                  (not (consp rest-input)))
             (mv-nth 0 (regex-side-conditions-p tree nil nil))))
  :enable (regex-parse-pattern
           regex-side-conditions-p-of-regex-parse-alternation-when-after))

(defruled regex-side-conditions-p-of-regex-parse
  (b* ((tree (regex-parse text)))
    (implies (and (not (fty::reserrp tree))
                  (unicode::scalar-value-listp text))
             (mv-nth 0 (regex-side-conditions-p tree nil nil))))
  :enable (regex-parse
           regex-side-conditions-p-of-regex-parse-pattern))

(defrule regex-pattern-tree-p-of-regex-parse
  :short "The tree that the parser returns for a text
          of Unicode scalar values is a tree of the rule @('pattern')
          of the grammar that meets the side conditions."
  (b* ((tree (regex-parse text)))
    (implies (and (not (fty::reserrp tree))
                  (unicode::scalar-value-listp text))
             (regex-pattern-tree-p tree)))
  :enable (regex-pattern-tree-p
           regex-side-conditions-p-of-regex-parse))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-theory (disable regex-side-conditions-p-of-regex-parse-class
                    regex-side-conditions-p-of-regex-parse-class-set
                    regex-side-conditions-list-p-of-regex-parse-class-set-rest
                    regex-side-conditions-p-of-regex-parse-class-union
                    regex-side-conditions-list-p-of-regex-parse-class-units
                    regex-side-conditions-p-of-regex-parse-class-unit
                    regex-side-conditions-p-of-regex-parse-alternation
                    regex-side-conditions-list-p-of-regex-parse-alternation-rest
                    regex-side-conditions-p-of-regex-parse-concatenation
                    regex-side-conditions-list-p-of-regex-parse-items
                    regex-side-conditions-p-of-regex-parse-item
                    regex-side-conditions-p-of-regex-parse-repetition
                    regex-side-conditions-p-of-regex-parse-atom
                    regex-side-conditions-p-of-regex-parse-group))
