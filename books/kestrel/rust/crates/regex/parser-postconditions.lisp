; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "parser-grammar-soundness")

(include-book "kestrel/unicode/code-points" :dir :system)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/last" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/typed-lists/nat-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ regex-parser-postconditions
  :parents (regex-parser)
  :short "Theorems about what each function of the parser of the patterns
          of the crate @('regex') returns and where it stops."
  :long
  (xdoc::topstring
   (xdoc::p
    "These theorems are used in the proof that the tree
     that the parser returns meets the side conditions
     (see @(see regex-parser-side-conditions)).
     Most of the side conditions are about what comes after a part of a tree:
     white space takes all the white space that is there,
     an operator takes the question mark that follows it, and so on
     (see @(see regex-side-conditions)).
     The parser meets them because of where its functions stop,
     and the theorems here say where that is.
     None of them is about the predicate of the side conditions
     on a whole tree; some are about the conditions of one rule.
     All of them are disabled.")
   (xdoc::h3 "The families of lemmas")
   (xdoc::p
    "There are four families with a lemma for each function
     that @(tsee abnf::defdefparse) generates,
     generated from the list of those functions
     (see @(tsee regex-generated-parsers)),
     with lemmas written by hand for the other functions.")
   (xdoc::ul
    (xdoc::li
     "@('regex-tree-rule-p-of-f'):
      the tree that @('f') returns is of the rule that @('f') parses,
      and of no rule if @('f') parses a group or an option.")
    (xdoc::li
     "@('scalar-value-listp-of-rest-of-f'):
      if the input is a list of Unicode scalar values,
      the rest of the input is too.")
    (xdoc::li
     "@('not-reserrp-of-f'), for a function of an option:
      the function returns no error.")
    (xdoc::li
     "@('end-of-f'), for a function of a repetition of zero or more times:
      at the rest of the input, the element of the repetition
      is not parsed."))
   (xdoc::p
    "The function @(tsee regex-family-names) gives the names
     of the lemmas of a family, to enable them together.")
   (xdoc::h3 "Scalar values")
   (xdoc::p
    "A comment ends at a line feed or at the end of the text.
     That the parser stops a comment there
     depends on each character being a line feed
     or matching the rule @('not-line-feed'),
     which is true of a Unicode scalar value
     and false of a surrogate code point.
     So the theorems about comments, and those that depend on them,
     have the hypothesis that the input is a list of scalar values
     (see @(tsee unicode::scalar-value-listp)),
     and the second family carries that hypothesis
     from the input of a function to the rest of its input.")
   (xdoc::h3 "What a function parses")
   (xdoc::p
    "Three predicates of the side conditions ask the grammar
     whether a text is white space, an operator of classes
     or an ASCII class.
     The theorems here say that the parser agrees with them:
     if the predicate is true of the start of the input,
     the function of the rule returns a tree.
     For the rules whose alternatives are single terminals,
     this follows from one theorem about @(tsee regex-parse-terminals),
     @('not-reserrp-of-regex-parse-terminals-when-match'):
     if a leaf matches the alternation of a rule
     and the input starts with the numbers of the leaf,
     the function returns a tree.
     For the ASCII classes the proof goes through the fourteen names:
     a text of which @(tsee regex-ascii-class-text-p) is true
     is one of the names between its brackets,
     and the parser is run on each.")
   (xdoc::h3 "Where a function stops")
   (xdoc::p
    "The other theorems are about the rest of the input of a function:
     after the white space of the rule @('ws') with the flag @('x') on,
     the input does not start with white space or with a comment;
     after the rule @('sp') it does not start with white space;
     an operator of repetition that is not lazy
     is not followed by a question mark,
     and the operators that the parser returns
     meet the condition on lazy operators
     (see @(tsee regex-lazy-condition-p));
     the start of a class takes the bracket or the hyphens that are there;
     and an item of a class that a hyphen follows
     is followed by what stops a range
     (see @(tsee regex-range-stop-p)).
     Many of these come from two consequences
     of the input decomposition of a function
     (see @(see regex-parser-input-decomposition)),
     which the macro @('def-regex-tree-start') states for a function:
     the first character of its tree is the first of its input,
     and the rest is its input if its tree has no characters."))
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

; The rule and the parts of a tree that is built, and the rule of a leaf.

(defruled regex-tree-rule-p-of-tree-leafterm
  (not (regex-tree-rule-p (abnf::tree-leafterm nats) name))
  :enable regex-tree-rule-p)

(defruled regex-tree-rule-p-of-tree-nonleaf
  (equal (regex-tree-rule-p (abnf::tree-nonleaf rulename? branches) name)
         (equal (abnf::rulename-option-fix rulename?)
                (abnf::rulename (acl2::str-fix name))))
  :enable regex-tree-rule-p)

(defruled regex-tree-part-of-tree-nonleaf
  (equal (regex-tree-part (abnf::tree-nonleaf rulename? branches) index)
         (abnf::tree-list-fix (nth index (abnf::tree-list-list-fix branches))))
  :enable regex-tree-part)

(defruled regex-tree-rule-p-when-leafterm
  (implies (equal (abnf::tree-kind tree) :leafterm)
           (not (regex-tree-rule-p tree name)))
  :enable regex-tree-rule-p)

(local (in-theory (enable regex-tree-rule-p-of-tree-leafterm
                          regex-tree-rule-p-of-tree-nonleaf
                          regex-tree-part-of-tree-nonleaf
                          regex-tree-rule-p-when-leafterm
                          tree-kind-of-parse-direct
                          tree-kind-of-parse-range
                          tree-kind-of-parse-ichars
                          tree-kind-of-parse-schars)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lemmas of the earlier books for the generated functions.

(define regex-generated-lemma-names ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The names of the lemmas of the generated functions
          that the two earlier books of theorems have."
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       (rest (regex-generated-lemma-names (cdr entries))))
    (append
     (list (packn-pos (list 'input-decomposition-of- function) 'rust)
           (packn-pos (list (if (member-eq kind '(:star :plus))
                                'regex-cst-list-rep-matchp-of-
                              'regex-cst-matchp-of-)
                            function)
                      'rust))
     (and (member-eq kind '(:tree :plus))
          (list (packn-pos (list 'rest-input-of- function '-when-error)
                           'rust)))
     rest)))

(make-event
 `(local (in-theory (enable ,@(regex-generated-lemma-names
                               (regex-generated-parsers (w state)))))))

(local (in-theory (enable input-decomposition-of-regex-parse-terminal-rule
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
                          not-reserrp-of-regex-parse-on-ws)))

(local (in-theory (enable input-decomposition-of-regex-parse-terminal-rule
                          rest-input-of-regex-parse-terminal-rule-when-error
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
                          regex-tree-list-list-codes-of-cons)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rule of the tree of each function.

(defruled regex-tree-rule-p-of-regex-parse-terminal-rule
  (b* (((mv tree &) (regex-parse-terminal-rule name alternation input)))
    (implies (not (fty::reserrp tree))
             (equal (regex-tree-rule-p tree name2)
                    (equal (abnf::rulename name)
                           (abnf::rulename (acl2::str-fix name2))))))
  :enable regex-parse-terminal-rule)

(local (in-theory (enable regex-tree-rule-p-of-regex-parse-terminal-rule)))

(define regex-tree-rule-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas on the rule of the tree of each generated function."
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       (what (third (car entries)))
       ((unless (member-eq kind '(:tree :option)))
        (regex-tree-rule-events (cdr entries)))
       (name (packn-pos (list 'regex-tree-rule-p-of- function) 'rust))
       (rule (and (eq kind :tree)
                  (abnf::element-case what :rulename)
                  (abnf::element-rulename->get what))))
    (list* `(defruled ,name
              (b* (((mv tree &) (,function input)))
                (implies (not (fty::reserrp tree))
                         (equal (regex-tree-rule-p tree name)
                                ,(if rule
                                     `(equal ',rule
                                             (abnf::rulename
                                              (acl2::str-fix name)))
                                   nil))))
              :enable (,function regex-tree-rule-p))
           `(local (in-theory (enable ,name)))
           (regex-tree-rule-events (cdr entries)))))

(make-event
 `(progn ,@(regex-tree-rule-events (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rest of the input is a list of scalar values if the input is.
; The first five lemmas are about the ABNF parsing primitives
; and about the scalar values of the Unicode library.

(local (in-theory (enable unicode::nat-listp-when-code-point-listp)))

(defruled scalar-value-listp-of-rest-of-parse-next
  (b* (((mv & rest-input) (abnf::parse-next input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable abnf::parse-next)

(defruled scalar-value-listp-of-rest-of-parse-direct
  (b* (((mv & rest-input) (abnf::parse-direct nats input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable (abnf::parse-direct
           scalar-value-listp-of-rest-of-parse-direct-aux)
  :prep-lemmas
  ((defruled scalar-value-listp-of-rest-of-parse-direct-aux
     (b* (((mv & rest-input) (abnf::parse-direct-aux nats input)))
       (implies (unicode::scalar-value-listp input)
                (unicode::scalar-value-listp rest-input)))
     :induct t
     :enable (abnf::parse-direct-aux
              scalar-value-listp-of-rest-of-parse-next))))

(defruled scalar-value-listp-of-rest-of-parse-range
  (b* (((mv & rest-input) (abnf::parse-range min max input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable (abnf::parse-range
           scalar-value-listp-of-rest-of-parse-next))

(defruled scalar-value-listp-of-rest-of-parse-ichars
  (b* (((mv & rest-input) (abnf::parse-ichars chars input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable (abnf::parse-ichars
           scalar-value-listp-of-rest-of-parse-ichars-aux)
  :prep-lemmas
  ((defruled scalar-value-listp-of-rest-of-parse-ichars-aux
     (b* (((mv & rest-input) (abnf::parse-ichars-aux chars input)))
       (implies (unicode::scalar-value-listp input)
                (unicode::scalar-value-listp rest-input)))
     :induct t
     :enable (abnf::parse-ichars-aux
              scalar-value-listp-of-rest-of-parse-next))))

(defruled scalar-value-listp-of-rest-of-parse-schars
  (b* (((mv & rest-input) (abnf::parse-schars chars input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable (abnf::parse-schars
           scalar-value-listp-of-rest-of-parse-schars-aux)
  :prep-lemmas
  ((defruled scalar-value-listp-of-rest-of-parse-schars-aux
     (b* (((mv & rest-input) (abnf::parse-schars-aux chars input)))
       (implies (unicode::scalar-value-listp input)
                (unicode::scalar-value-listp rest-input)))
     :induct t
     :enable (abnf::parse-schars-aux
              scalar-value-listp-of-rest-of-parse-next))))

(local (in-theory (enable scalar-value-listp-of-rest-of-parse-direct
                          scalar-value-listp-of-rest-of-parse-range
                          scalar-value-listp-of-rest-of-parse-ichars
                          scalar-value-listp-of-rest-of-parse-schars)))

(defruled scalar-value-listp-of-rest-of-regex-parse-terminal-rule
  (b* (((mv & rest-input)
        (regex-parse-terminal-rule name alternation input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable (regex-parse-terminal-rule
           scalar-value-listp-of-rest-of-regex-parse-terminals)
  :prep-lemmas
  ((defruled scalar-value-listp-of-rest-of-regex-parse-terminals
     (b* (((mv & rest-input) (regex-parse-terminals alternation input)))
       (implies (unicode::scalar-value-listp input)
                (unicode::scalar-value-listp rest-input)))
     :induct t
     :enable regex-parse-terminals)))

(local
 (in-theory
  (enable scalar-value-listp-of-rest-of-regex-parse-terminal-rule)))

(define regex-rest-scalar-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas that the rest of the input of each generated function
          is a list of scalar values if the input is."
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       (name (packn-pos (list 'scalar-value-listp-of-rest-of- function)
                        'rust)))
    (list* `(defruled ,name
              (b* (((mv & rest-input) (,function input)))
                (implies (unicode::scalar-value-listp input)
                         (unicode::scalar-value-listp rest-input)))
              ,@(and (eq kind :star) `(:induct (,function input)))
              :enable ,function)
           `(local (in-theory (enable ,name)))
           (regex-rest-scalar-events (cdr entries)))))

(make-event
 `(progn ,@(regex-rest-scalar-events (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A leaf that matches the alternation of a terminal rule is parsed.

(defruledl consp-of-input-when-prefixp-of-one
  (implies (and (acl2::prefixp (nat-list-fix nats) (nat-list-fix input))
                (equal (len nats) 1))
           (consp input))
  :enable (acl2::prefixp nat-list-fix len))

(defruledl car-of-input-when-prefixp-of-one
  (implies (and (acl2::prefixp (nat-list-fix nats) (nat-list-fix input))
                (equal (len nats) 1))
           (equal (nfix (car input))
                  (car (nat-list-fix nats))))
  :enable (acl2::prefixp nat-list-fix len))

(defruled not-reserrp-of-regex-parse-terminals-when-match
  (implies (and (regex-terminal-alternation-p alternation)
                (abnf::tree-list-list-match-alternation-p
                 (list (list (abnf::tree-leafterm nats)))
                 alternation
                 rules)
                (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
           (not (fty::reserrp
                 (mv-nth 0 (regex-parse-terminals alternation input)))))
  :induct (regex-parse-terminals alternation input)
  :enable (regex-parse-terminals
           regex-terminal-alternation-p
           abnf::tree-list-match-repetition-p-of-1-repetition
           abnf::tree-match-num-val-p
           abnf::tree-match-char-val-p
           not-reserrp-of-parse-direct-when-prefixp
           reserrp-of-parse-range
           not-reserrp-of-parse-ichars-when-match
           not-reserrp-of-parse-schars-when-match
           consp-of-input-when-prefixp-of-one
           car-of-input-when-prefixp-of-one
           nfix)
  :expand ((abnf::tree-list-list-match-alternation-p
            (list (list (abnf::tree-leafterm nats)))
            alternation
            rules)
           (:free (concatenation)
            (abnf::tree-list-list-match-concatenation-p
             (list (list (abnf::tree-leafterm nats)))
             concatenation
             rules))
           (:free (element)
            (abnf::tree-match-element-p (abnf::tree-leafterm nats)
                                        element
                                        rules))))

(defruled not-reserrp-of-regex-parse-terminal-rule-when-match
  (implies (and (regex-terminal-alternation-p alternation)
                (abnf::tree-list-list-match-alternation-p
                 (list (list (abnf::tree-leafterm nats)))
                 alternation
                 rules)
                (acl2::prefixp (nat-list-fix nats) (nat-list-fix input)))
           (not (fty::reserrp
                 (mv-nth 0 (regex-parse-terminal-rule name
                                                      alternation
                                                      input)))))
  :enable (regex-parse-terminal-rule
           not-reserrp-of-regex-parse-terminals-when-match))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A function of an option returns no error.

(define regex-option-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas that the generated functions of options
          return no error."
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       ((unless (eq kind :option)) (regex-option-events (cdr entries)))
       (name (packn-pos (list 'not-reserrp-of- function) 'rust)))
    (list* `(defruled ,name
              (not (fty::reserrp (mv-nth 0 (,function input))))
              :enable ,function)
           `(local (in-theory (enable ,name)))
           (regex-option-events (cdr entries)))))

(make-event
 `(progn ,@(regex-option-events (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Where a repetition of zero or more times ends,
; its element is not parsed.

(define regex-parser-on-p ((function symbolp))
  :mode :program
  :hooks nil
  :short "Check if a generated function is of the family
          for the flag @('x') on."
  (equal (search "REGEX-PARSE-ON-" (symbol-name function)) 0))

(define regex-repetition-element-call ((function symbolp)
                                       (repetition abnf::repetitionp)
                                       (input symbolp))
  :mode :program
  :hooks nil
  :short "The call, on an input, of the function that parses
          the element of the repetition of a generated function."
  (b* ((on (regex-parser-on-p function))
       (element (abnf::repetition->element repetition)))
    (abnf::element-case
     element
     :rulename (list (packn-pos (list (if on
                                          'regex-parse-on-
                                        'regex-parse-off-)
                                      (str::upcase-string
                                       (abnf::rulename->get element.get)))
                                'rust)
                     input)
     :group (list (cdr (assoc-equal element.get
                                    (if on
                                        *defparse-regex-on-group-table*
                                      *defparse-regex-off-group-table*)))
                  input)
     :option nil
     :char-val nil
     :num-val nil
     :prose-val nil)))

(define regex-repetition-end-events ((entries true-listp))
  :mode :program
  :hooks nil
  :short "The lemmas that the element of a repetition of zero or more times
          is not parsed where the repetition ends."
  (b* (((when (endp entries)) nil)
       (function (first (car entries)))
       (kind (second (car entries)))
       ((unless (eq kind :star))
        (regex-repetition-end-events (cdr entries)))
       (name (packn-pos (list 'end-of- function) 'rust)))
    (list* `(defruled ,name
              (b* (((mv & rest-input) (,function input)))
                (fty::reserrp
                 (mv-nth 0 ,(regex-repetition-element-call
                             function (third (car entries)) 'rest-input))))
              :induct (,function input)
              :enable ,function)
           `(local (in-theory (enable ,name)))
           (regex-repetition-end-events (cdr entries)))))

(make-event
 `(progn ,@(regex-repetition-end-events (regex-generated-parsers (w state)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; White space.

(defruled match-of-leaf-when-regex-white-space-p
  (implies (regex-white-space-p code)
           (abnf::tree-list-list-match-alternation-p
            (list (list (abnf::tree-leafterm (list code))))
            (regex-rule-alternation "white-space")
            *regex-grammar*))
  :enable (regex-white-space-p
           regex-cst-matchp$)
  :expand ((:free (tree)
            (abnf::tree-match-element-p tree
                                        (regex-rule-element "white-space")
                                        *regex-grammar*))))

(defruled regex-white-space-p-when-not-parsed
  (implies (and (fty::reserrp
                 (mv-nth 0 (regex-parse-on-white-space input)))
                (consp input))
           (not (regex-white-space-p (car input))))
  :enable (match-of-leaf-when-regex-white-space-p
           not-reserrp-of-regex-parse-terminal-rule-when-match
           acl2::prefixp)
  :expand (nat-list-fix input)
  :restrict ((not-reserrp-of-regex-parse-terminal-rule-when-match
              ((nats (list (car input)))
               (rules *regex-grammar*)))))

(defruled regex-sp-condition-p-of-regex-parse-on-repetition-*-white-space
  (b* (((mv & rest-input)
        (regex-parse-on-repetition-*-white-space input)))
    (regex-sp-condition-p rest-input))
  :enable (regex-sp-condition-p
           regex-white-space-p-when-not-parsed))

(defruled regex-sp-condition-p-of-regex-parse-off-repetition-*-white-space
  (b* (((mv & rest-input)
        (regex-parse-off-repetition-*-white-space input)))
    (regex-sp-condition-p rest-input))
  :enable (regex-sp-condition-p
           regex-white-space-p-when-not-parsed))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Comments.

(defruled regex-parse-on-comment-when-not-parsed
  (implies (and (fty::reserrp (mv-nth 0 (regex-parse-on-comment input)))
                (consp input))
           (not (equal (nfix (car input)) (char-code #\#))))
  :enable (regex-parse-on-comment
           reserrp-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled regex-ws-start-p-when-not-parsed
  (implies (fty::reserrp
            (mv-nth 0 (regex-parse-on-group-white-space-or-comment input)))
           (not (regex-ws-start-p input)))
  :enable (regex-parse-on-group-white-space-or-comment
           regex-ws-start-p
           regex-white-space-p-when-not-parsed
           regex-parse-on-comment-when-not-parsed
           nat-list-fix))

(defruled

  regex-ws-start-p-of-regex-parse-on-repetition-*-white-space-or-comment
  (b* (((mv & rest-input)
        (regex-parse-on-repetition-*-white-space-or-comment input)))
    (not (regex-ws-start-p rest-input)))
  :enable regex-ws-start-p-when-not-parsed)

(defruled regex-ws-start-p-of-regex-parse-on-ws
  (b* (((mv & rest-input) (regex-parse-on-ws input)))
    (not (regex-ws-start-p rest-input)))
  :enable
  (regex-parse-on-ws
   regex-ws-start-p-of-regex-parse-on-repetition-*-white-space-or-comment))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Line feeds.

(defruled regex-tree-codes-of-regex-parse-on-option-line-feed
  (b* (((mv tree &) (regex-parse-on-option-line-feed input)))
    (equal (regex-tree-codes tree)
           (if (equal (car (nat-list-fix input)) 10)
               (list 10)
             nil)))
  :enable (regex-parse-on-option-line-feed
           regex-parse-terminal-rule
           regex-parse-terminals
           reserrp-of-parse-direct-when-one-number
           rest-of-parse-direct-when-one-number
           tree->string-of-parse-direct-when-one-number
           regex-tree-codes-when-tree-terminatedp
           tree-terminatedp-of-parse-direct)
  :expand (nat-list-fix input))

(defruled rest-of-regex-parse-on-option-line-feed
  (b* (((mv & rest-input) (regex-parse-on-option-line-feed input)))
    (equal rest-input
           (if (equal (car (nat-list-fix input)) 10)
               (cdr (nat-list-fix input))
             (nat-list-fix input))))
  :enable (regex-parse-on-option-line-feed
           regex-parse-terminal-rule
           regex-parse-terminals
           reserrp-of-parse-direct-when-one-number
           rest-of-parse-direct-when-one-number)
  :expand (nat-list-fix input))

(defruled regex-parse-on-not-line-feed-when-not-parsed
  (implies (and (fty::reserrp
                 (mv-nth 0 (regex-parse-on-not-line-feed input)))
                (unicode::scalar-value-listp input)
                (consp input))
           (equal (car input) 10))
  :enable (regex-parse-terminal-rule
           regex-parse-terminals
           reserrp-of-parse-range
           unicode::scalar-value-p-alt-def
           nfix))

(defruled consp-of-rest-of-regex-parse-on-repetition-*-not-line-feed
  (b* (((mv & rest-input)
        (regex-parse-on-repetition-*-not-line-feed input)))
    (implies (and (unicode::scalar-value-listp input)
                  (not (equal (car rest-input) 10)))
             (not (consp rest-input))))
  :enable
  (regex-parse-on-not-line-feed-when-not-parsed
   scalar-value-listp-of-rest-of-regex-parse-on-repetition-*-not-line-feed))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The names of the lemmas of a family, for theories.

(define regex-family-names ((prefix symbolp)
                            (suffix symbolp)
                            (kinds symbol-listp)
                            (entries true-listp))
  :mode :program
  :hooks nil
  :short "The names of the lemmas of a family,
          for the generated functions of some kinds."
  (cond ((endp entries) nil)
        ((member-eq (second (car entries)) kinds)
         (cons (packn-pos (list prefix (first (car entries)) suffix) 'rust)
               (regex-family-names prefix suffix kinds (cdr entries))))
        (t (regex-family-names prefix suffix kinds (cdr entries)))))

(local
 (in-theory
  (enable
   regex-ws-start-p-of-regex-parse-on-repetition-*-white-space-or-comment
   regex-ws-start-p-of-regex-parse-on-ws
   regex-sp-condition-p-of-regex-parse-on-repetition-*-white-space
   regex-sp-condition-p-of-regex-parse-off-repetition-*-white-space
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

; The three functions before the cliques.

(defruled scalar-value-listp-of-rest-of-regex-parse-class-start
  (b* (((mv & rest-input) (regex-parse-class-start input x)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable regex-parse-class-start)

(defruled scalar-value-listp-of-rest-of-regex-parse-flags
  (b* (((mv & rest-input) (regex-parse-flags input)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable regex-parse-flags)

(defruled scalar-value-listp-of-rest-of-regex-parse-simple-atom
  (b* (((mv & rest-input) (regex-parse-simple-atom input x)))
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input)))
  :enable regex-parse-simple-atom)

(local
 (in-theory
  (enable
   scalar-value-listp-of-rest-of-regex-parse-class-start
   scalar-value-listp-of-rest-of-regex-parse-flags
   scalar-value-listp-of-rest-of-regex-parse-simple-atom)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The start of a tree, and the rest when a tree has no characters.

(defmacro def-regex-tree-start (function &rest args)
  (b* ((decomposition
        (packn-pos (list 'input-decomposition-of- function) 'rust))
       (reverse (packn-pos (list 'input-of- function) 'rust))
       (call `(,function input ,@args)))
    `(encapsulate
       ()
       (defruledl ,reverse
         (b* (((mv tree rest-input) ,call))
           (implies (not (fty::reserrp tree))
                    (equal (nat-list-fix input)
                           (append (regex-tree-codes tree) rest-input)))))
       (defruled ,(packn-pos (list 'car-of-regex-tree-codes-of- function)
                             'rust)
         (b* (((mv tree &) ,call))
           (implies (and (not (fty::reserrp tree))
                         (consp (regex-tree-codes tree)))
                    (equal (car (regex-tree-codes tree))
                           (car (nat-list-fix input)))))
         :enable ,reverse
         :disable ,decomposition)
       (defruled ,(packn-pos (list 'rest-of- function '-when-no-codes)
                             'rust)
         (b* (((mv tree rest-input) ,call))
           (implies (and (not (fty::reserrp tree))
                         (not (consp (regex-tree-codes tree))))
                    (equal rest-input
                           (nat-list-fix input))))
         :enable ,reverse
         :disable ,decomposition))))

(def-regex-tree-start regex-parse-class-start x)

(def-regex-tree-start regex-parse-class-set x)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The start of a class.

(defruled regex-ws-start-p-of-rest-of-regex-parse-on-group-hyphen-ws
  (b* (((mv tree rest-input) (regex-parse-on-group-hyphen-ws input)))
    (implies (not (fty::reserrp tree))
             (not (regex-ws-start-p rest-input))))
  :enable regex-parse-on-group-hyphen-ws)

(defruled regex-ws-start-p-of-rest-of-regex-parse-on-repetition-*-hyphen-ws
  (b* (((mv & rest-input) (regex-parse-on-repetition-*-hyphen-ws input)))
    (implies (not (regex-ws-start-p input))
             (not (regex-ws-start-p rest-input))))
  :induct t
  :enable (regex-parse-on-repetition-*-hyphen-ws
           regex-ws-start-p-of-rest-of-regex-parse-on-group-hyphen-ws))

(defruled regex-ws-start-p-of-rest-of-regex-parse-on-option-caret-ws
  (b* (((mv & rest-input) (regex-parse-on-option-caret-ws input)))
    (implies (not (regex-ws-start-p input))
             (not (regex-ws-start-p rest-input))))
  :enable regex-parse-on-option-caret-ws)

(defruled regex-ws-start-p-of-rest-of-regex-parse-class-start
  (b* (((mv & rest-input) (regex-parse-class-start input t)))
    (implies (not (regex-ws-start-p input))
             (not (regex-ws-start-p rest-input))))
  :enable (regex-parse-class-start
           regex-ws-start-p-of-rest-of-regex-parse-on-repetition-*-hyphen-ws))

(defruled car-of-rest-of-regex-parse-on-option-caret-ws
  (b* (((mv tree rest-input) (regex-parse-on-option-caret-ws input)))
    (implies (not (consp (regex-tree-codes tree)))
             (not (equal (car rest-input) (char-code #\^)))))
  :enable (regex-parse-on-option-caret-ws
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled car-of-rest-of-regex-parse-off-option-caret-ws
  (b* (((mv tree rest-input) (regex-parse-off-option-caret-ws input)))
    (implies (not (consp (regex-tree-codes tree)))
             (not (equal (car rest-input) (char-code #\^)))))
  :enable (regex-parse-off-option-caret-ws
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled consp-of-regex-tree-codes-of-regex-parse-class-start
  (b* (((mv tree &) (regex-parse-class-start input x)))
    (implies (and (not (fty::reserrp tree))
                  (equal (car (nat-list-fix input)) (char-code #\])))
             (consp (regex-tree-codes tree))))
  :enable (regex-parse-class-start
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled regex-parse-group-hyphen-ws-when-not-parsed
  (and (implies (and (fty::reserrp
                      (mv-nth 0 (regex-parse-on-group-hyphen-ws input)))
                     (nat-listp input))
                (not (equal (car input) (char-code #\-))))
       (implies (and (fty::reserrp
                      (mv-nth 0 (regex-parse-off-group-hyphen-ws input)))
                     (nat-listp input))
                (not (equal (car input) (char-code #\-)))))
  :enable (regex-parse-on-group-hyphen-ws
           regex-parse-off-group-hyphen-ws
           reserrp-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-rest-of-regex-parse-repetition-*-hyphen-ws
  (and (not (equal (car (mv-nth 1 (regex-parse-on-repetition-*-hyphen-ws
                                   input)))
                   (char-code #\-)))
       (not (equal (car (mv-nth 1 (regex-parse-off-repetition-*-hyphen-ws
                                   input)))
                   (char-code #\-))))
  :enable regex-parse-group-hyphen-ws-when-not-parsed)

(defruled car-of-rest-of-regex-parse-class-start
  (b* (((mv tree rest-input) (regex-parse-class-start input x)))
    (implies (and (not (fty::reserrp tree))
                  (not (equal (car (nat-list-fix input)) (char-code #\]))))
             (not (equal (car rest-input) (char-code #\-)))))
  :enable (regex-parse-class-start
           reserrp-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           car-of-rest-of-regex-parse-repetition-*-hyphen-ws)
  :expand (nat-list-fix input))

(defruled consp-of-regex-tree-list-codes-of-repetition-*-hyphen-ws
  (implies (and (nat-listp input)
                (equal (car input) (char-code #\-)))
           (and (consp (regex-tree-list-codes
                        (mv-nth 0 (regex-parse-on-repetition-*-hyphen-ws
                                   input))))
                (consp (regex-tree-list-codes
                        (mv-nth 0 (regex-parse-off-repetition-*-hyphen-ws
                                   input))))))
  :expand ((regex-parse-on-repetition-*-hyphen-ws input)
           (regex-parse-off-repetition-*-hyphen-ws input))
  :enable (regex-parse-on-group-hyphen-ws
           regex-parse-off-group-hyphen-ws
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-input-of-regex-parse-class-start-when-no-codes
  (implies (and (not (consp (regex-tree-codes
                             (mv-nth 0 (regex-parse-class-start input x)))))
                (not (fty::reserrp
                      (mv-nth 0 (regex-parse-class-start input x))))
                (nat-listp input))
           (and (not (equal (car input) (char-code #\])))
                (not (equal (car input) (char-code #\-)))))
  :enable (regex-parse-class-start
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           consp-of-regex-tree-list-codes-of-repetition-*-hyphen-ws))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Operators of classes.

(defruled match-of-leaf-when-regex-class-operator-start-p
  (implies (regex-class-operator-start-p text)
           (abnf::tree-list-list-match-alternation-p
            (list (list (abnf::tree-leafterm (list (car text) (cadr text)))))
            (regex-rule-alternation "class-operator")
            *regex-grammar*))
  :enable (regex-class-operator-start-p
           regex-cst-matchp$)
  :expand ((:free (tree)
            (abnf::tree-match-element-p tree
                                        (regex-rule-element "class-operator")
                                        *regex-grammar*))))

(defruled regex-class-operator-start-p-when-not-parsed
  (implies (fty::reserrp (mv-nth 0 (regex-parse-off-class-operator input)))
           (not (regex-class-operator-start-p input)))
  :enable (match-of-leaf-when-regex-class-operator-start-p
           not-reserrp-of-regex-parse-terminal-rule-when-match
           acl2::prefixp)
  :expand ((nat-list-fix input)
           (nat-list-fix (cdr input))
           (regex-class-operator-start-p input))
  :restrict ((not-reserrp-of-regex-parse-terminal-rule-when-match
              ((nats (list (car input) (cadr input)))
               (rules *regex-grammar*)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules of the trees of a class and of a unit.

(defruled regex-tree-rule-p-of-regex-parse-class
  (b* (((mv tree &) (regex-parse-class input x)))
    (implies (not (fty::reserrp tree))
             (equal (regex-tree-rule-p tree name)
                    (equal (abnf::rulename "class")
                           (abnf::rulename (acl2::str-fix name))))))
  :expand (regex-parse-class input x))

(defruled regex-tree-rule-p-of-regex-parse-class-unit
  (b* (((mv tree &) (regex-parse-class-unit input x)))
    (implies (not (fty::reserrp tree))
             (equal (regex-tree-rule-p tree name)
                    (equal (abnf::rulename "class-unit")
                           (abnf::rulename (acl2::str-fix name))))))
  :expand (regex-parse-class-unit input x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An item of a class that a hyphen follows.

(defruled regex-range-stop-p-after-regex-parse-class-unit-on
  (b* (((mv tree rest-input) (regex-parse-class-unit input t))
       ((mv & after) (regex-parse-on-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (regex-tree-rule-p (car (regex-tree-part tree 0))
                                     "class-item")
                  (consp after)
                  (equal (nfix (car after)) (char-code #\-)))
             (regex-range-stop-p
              (regex-next-after-hyphen (cdr after) t))))
  :expand (regex-parse-class-unit input t)
  :enable (regex-tree-rule-p-of-regex-parse-class
           regex-range-stop-p
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled regex-range-stop-p-after-regex-parse-class-unit-off
  (b* (((mv tree rest-input) (regex-parse-class-unit input nil))
       ((mv & after) (regex-parse-off-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (regex-tree-rule-p (car (regex-tree-part tree 0))
                                     "class-item")
                  (consp after)
                  (equal (nfix (car after)) (char-code #\-)))
             (regex-range-stop-p
              (regex-next-after-hyphen (cdr after) nil))))
  :expand (regex-parse-class-unit input nil)
  :enable (regex-tree-rule-p-of-regex-parse-class
           regex-range-stop-p
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; ASCII classes.

(defruled nats-match-of-ascii-class-brackets
  (and (equal (abnf::nats-match-insensitive-chars-p nats '(#\[ #\:))
              (equal (nat-list-fix nats) '(91 58)))
       (equal (abnf::nats-match-insensitive-chars-p nats '(#\: #\]))
              (equal (nat-list-fix nats) '(58 93))))
  :enable abnf::nat-match-insensitive-char-p
  :expand ((nat-list-fix nats)
           (nat-list-fix (cdr nats))
           (nat-list-fix (cddr nats))))

(defruled not-reserrp-of-regex-parse-off-ascii-class-when-name
  (implies (and (nat-listp name)
                (abnf::tree-list-list-match-alternation-p
                 (list (list (abnf::tree-leafterm name)))
                 (regex-rule-alternation "ascii-class-name")
                 *regex-grammar*))
           (and (not (fty::reserrp
                      (mv-nth 0 (regex-parse-off-ascii-class
                                 (list* 91 58
                                        (append name (list* 58 93 rest)))))))
                (not (fty::reserrp
                      (mv-nth 0 (regex-parse-off-ascii-class
                                 (list* 91 58 94
                                        (append name
                                                (list* 58 93 rest)))))))))
  :enable (abnf::tree-list-match-repetition-p-of-1-repetition
           abnf::tree-match-char-val-p
           nats-match-sensitive-chars-p-to-equal
           regex-parse-off-ascii-class
           regex-parse-off-option-caret
           regex-parse-terminal-rule
           regex-parse-terminals
           abnf::parse-ichars
           abnf::parse-schars
           abnf::parse-next
           abnf::nat-match-insensitive-char-p
           abnf::nat-match-sensitive-char-p
           binary-append)
  :expand ((:free (element)
            (abnf::tree-match-element-p (abnf::tree-leafterm name)
                                        element
                                        *regex-grammar*))
           (:free (chars input) (abnf::parse-ichars-aux chars input))
           (:free (chars input) (abnf::parse-schars-aux chars input))))

(local
 (defund regex-ascii-class-middle (text)
   (nat-list-fix (take (- (len text) 4) (cddr text)))))

(defruledl append-of-take-and-nthcdr-and-rest
  (implies (and (nat-listp x)
                (natp k)
                (<= k (len x)))
           (equal (append (nat-list-fix (take k x))
                          (append (nthcdr k x) rest))
                  (append x rest)))
  :induct (nthcdr k x)
  :enable (take nthcdr append nat-list-fix nat-listp nfix))

(defruledl nthcdr-of-cons-of-cons
  (implies (and (syntaxp (symbolp x))
                (consp x)
                (consp (cdr x))
                (integerp n)
                (<= 2 n))
           (equal (nthcdr n x)
                  (nthcdr (+ -2 n) (cddr x))))
  :expand ((nthcdr n x)
           (nthcdr (+ -1 n) (cdr x))))

(defruledl true-listp-when-nat-listp-for-ascii
  (implies (nat-listp x)
           (true-listp x))
  :induct t
  :enable nat-listp)

(defruledl append-when-regex-ascii-class-text-p
  (implies (and (syntaxp (symbolp text))
                (nat-listp text)
                (<= 4 (len text)))
           (equal (append text rest)
                  (list* (car text)
                         (cadr text)
                         (append (regex-ascii-class-middle text)
                                 (append (nthcdr (+ -2 (len text)) text)
                                         rest)))))
  :enable (regex-ascii-class-middle
           append-of-take-and-nthcdr-and-rest
           nthcdr-of-cons-of-cons
           true-listp-when-nat-listp-for-ascii
           fix
           natp)
  :expand ((append text rest)
           (append (cdr text) rest)
           (len text)
           (len (cdr text))))

(defruledl len-when-regex-ascii-class-text-p
  (implies (regex-ascii-class-text-p text)
           (<= 4 (len text)))
  :rule-classes :linear
  :enable regex-ascii-class-text-p)

(defruledl parts-when-regex-ascii-class-text-p
  (implies (and (regex-ascii-class-text-p text)
                (nat-listp text))
           (and (equal (car text) 91)
                (equal (cadr text) 58)
                (equal (nthcdr (+ -2 (len text)) text) '(58 93))))
  :enable (regex-ascii-class-text-p
           regex-cst-matchp$
           abnf::tree-list-match-repetition-p-of-1-repetition
           abnf::tree-match-char-val-p
           nats-match-of-ascii-class-brackets
           nfix)
  :disable abnf::tree-list-list-match-alternation-p-of-cons-alternation
  :expand ((:free (treess)
            (abnf::tree-list-list-match-alternation-p
             treess
             (regex-rule-alternation "ascii-class")
             *regex-grammar*))
           (:free (tree element)
            (abnf::tree-match-element-p tree element *regex-grammar*))))

(defruledl match-of-name-when-regex-ascii-class-text-p
  (implies (and (regex-ascii-class-text-p text)
                (nat-listp text))
           (b* ((middle (regex-ascii-class-middle text)))
             (and (implies (equal (car middle) 94)
                           (abnf::tree-list-list-match-alternation-p
                            (list (list (abnf::tree-leafterm (cdr middle))))
                            (regex-rule-alternation "ascii-class-name")
                            *regex-grammar*))
                  (implies (not (equal (car middle) 94))
                           (abnf::tree-list-list-match-alternation-p
                            (list (list (abnf::tree-leafterm middle)))
                            (regex-rule-alternation "ascii-class-name")
                            *regex-grammar*)))))
  :enable (regex-ascii-class-text-p
           regex-ascii-class-middle
           regex-cst-matchp$
           abnf::tree-list-match-repetition-p-of-1-repetition)
  :disable abnf::tree-list-list-match-alternation-p-of-cons-alternation
  :expand ((:free (treess)
            (abnf::tree-list-list-match-alternation-p
             treess
             (regex-rule-alternation "ascii-class")
             *regex-grammar*))
           (:free (tree element)
            (abnf::tree-match-element-p tree element *regex-grammar*))))

(defruledl consp-when-match-of-ascii-class-name
  (implies (abnf::tree-list-list-match-alternation-p
            (list (list (abnf::tree-leafterm name)))
            (regex-rule-alternation "ascii-class-name")
            *regex-grammar*)
           (consp name))
  :enable (abnf::tree-list-match-repetition-p-of-1-repetition
           abnf::tree-match-char-val-p
           nats-match-sensitive-chars-p-to-equal)
  :expand ((:free (element)
            (abnf::tree-match-element-p (abnf::tree-leafterm name)
                                        element
                                        *regex-grammar*))
           (nat-list-fix name)))

(defruledl nat-listp-of-regex-ascii-class-middle
  (nat-listp (regex-ascii-class-middle text))
  :enable regex-ascii-class-middle)

(defruledl append-when-caret
  (implies (equal (car x) 94)
           (equal (append x y)
                  (cons 94 (append (cdr x) y))))
  :enable append)

(defruled not-reserrp-of-regex-parse-off-ascii-class-when-text-p
  (implies (and (regex-ascii-class-text-p text)
                (nat-listp text))
           (not (fty::reserrp
                 (mv-nth 0 (regex-parse-off-ascii-class
                            (append text rest))))))
  :cases ((equal (car (regex-ascii-class-middle text)) 94))
  :enable (append-when-regex-ascii-class-text-p
           len-when-regex-ascii-class-text-p
           parts-when-regex-ascii-class-text-p
           match-of-name-when-regex-ascii-class-text-p
           nat-listp-of-regex-ascii-class-middle
           consp-when-match-of-ascii-class-name
           append-when-caret
           not-reserrp-of-regex-parse-off-ascii-class-when-name)
  :expand ((:free (rest) (append '(58 93) rest))
           (:free (rest) (append '(93) rest))))

(defruled regex-ascii-class-text-p-of-regex-parse-class
  (b* (((mv ascii &) (regex-parse-off-ascii-class input))
       ((mv tree &) (regex-parse-class input x)))
    (implies (and (fty::reserrp ascii)
                  (not (fty::reserrp tree)))
             (not (regex-ascii-class-text-p (regex-tree-codes tree)))))
  :enable (not-reserrp-of-regex-parse-off-ascii-class-when-text-p
           regex-parse-off-ascii-class-of-input-of-regex-parse-class)
  :disable input-decomposition-of-regex-parse-class
  :prep-lemmas
  ((defruled regex-parse-off-ascii-class-of-input-of-regex-parse-class
     (b* (((mv tree rest-input) (regex-parse-class input x)))
       (implies (not (fty::reserrp tree))
                (equal (regex-parse-off-ascii-class input)
                       (regex-parse-off-ascii-class
                        (append (regex-tree-codes tree) rest-input))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rest of the input of the functions for classes.

(local (in-theory (enable unicode::nat-listp-when-code-point-listp)))

(std::defret-mutual scalar-value-listp-of-rest-of-regex-parse-classes
  (defret scalar-value-listp-of-rest-of-regex-parse-class
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class input x)))))
    :fn regex-parse-class)
  (defret scalar-value-listp-of-rest-of-regex-parse-class-set
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class-set input x)))))
    :fn regex-parse-class-set)
  (defret scalar-value-listp-of-rest-of-regex-parse-class-set-rest
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class-set-rest input x)))))
    :fn regex-parse-class-set-rest)
  (defret scalar-value-listp-of-rest-of-regex-parse-class-union
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class-union input x)))))
    :fn regex-parse-class-union)
  (defret scalar-value-listp-of-rest-of-regex-parse-class-units
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class-units input x)))))
    :fn regex-parse-class-units)
  (defret scalar-value-listp-of-rest-of-regex-parse-class-unit
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-class-unit input x)))))
    :fn regex-parse-class-unit)
  :mutual-recursion regex-parse-classes)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Lazy operators.

(defruledl nfix-of-car-when-nat-listp
  (implies (and (nat-listp x)
                (consp x))
           (equal (nfix (car x))
                  (car x)))
  :enable nfix)

(defruled regex-tree-codes-of-regex-parse-on-option-question-mark
  (b* (((mv tree &) (regex-parse-on-option-question-mark input)))
    (equal (regex-tree-codes tree)
           (if (equal (car (nat-list-fix input)) (char-code #\?))
               (list (char-code #\?))
             nil)))
  :enable (regex-parse-on-option-question-mark
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled rest-of-regex-parse-on-option-question-mark
  (b* (((mv & rest-input) (regex-parse-on-option-question-mark input)))
    (equal rest-input
           (if (equal (car (nat-list-fix input)) (char-code #\?))
               (cdr (nat-list-fix input))
             (nat-list-fix input))))
  :enable (regex-parse-on-option-question-mark
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled regex-tree-codes-of-regex-parse-on-option-ws-question-mark
  (b* (((mv tree &) (regex-parse-on-option-ws-question-mark input))
       ((mv ws rest) (regex-parse-on-ws input)))
    (equal (regex-tree-codes tree)
           (if (equal (car rest) (char-code #\?))
               (append (regex-tree-codes ws) (list (char-code #\?)))
             nil)))
  :enable (regex-parse-on-option-ws-question-mark
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           nfix-of-car-when-nat-listp))

(defruled rest-of-regex-parse-on-option-ws-question-mark
  (b* (((mv & rest-input) (regex-parse-on-option-ws-question-mark input))
       ((mv & rest) (regex-parse-on-ws input)))
    (equal rest-input
           (if (equal (car rest) (char-code #\?))
               (cdr rest)
             (nat-list-fix input))))
  :enable (regex-parse-on-option-ws-question-mark
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           nfix-of-car-when-nat-listp))

(defruled start-and-end-of-regex-tree-codes-of-regex-parse-on-counted-operator
  (b* (((mv tree &) (regex-parse-on-counted-operator input))
       (codes (regex-tree-codes tree)))
    (implies (not (fty::reserrp tree))
             (and (consp codes)
                  (equal (car codes) (char-code #\{))
                  (equal (car (last codes)) (char-code #\})))))
  :enable (regex-parse-on-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(def-regex-tree-start regex-parse-on-repetition-operator)

(def-regex-tree-start regex-parse-on-ws)

(defruled car-of-rest-of-regex-parse-on-repetition-operator
  (b* (((mv tree rest-input) (regex-parse-on-repetition-operator input))
       (first (regex-tree-codes tree)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (not (and (consp first)
                            (equal (car first) (char-code #\{)))))
             (not (equal (car rest-input) (char-code #\?)))))
  :enable (regex-parse-on-repetition-operator
           regex-tree-codes-of-regex-parse-on-option-question-mark
           rest-of-regex-parse-on-option-question-mark
           regex-tree-codes-of-regex-parse-on-option-ws-question-mark
           rest-of-regex-parse-on-option-ws-question-mark
           start-and-end-of-regex-tree-codes-of-regex-parse-on-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-rest-of-regex-parse-on-ws-after-counted-operator
  (b* (((mv tree rest-input) (regex-parse-on-repetition-operator input))
       (first (regex-tree-codes tree))
       ((mv & rest) (regex-parse-on-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (consp first)
                  (equal (car first) (char-code #\{)))
             (not (equal (car rest) (char-code #\?)))))
  :enable (regex-parse-on-repetition-operator
           regex-tree-codes-of-regex-parse-on-option-question-mark
           rest-of-regex-parse-on-option-question-mark
           regex-tree-codes-of-regex-parse-on-option-ws-question-mark
           rest-of-regex-parse-on-option-ws-question-mark
           start-and-end-of-regex-tree-codes-of-regex-parse-on-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-rest-of-regex-parse-on-repetition-operator-when-no-ws
  (b* (((mv tree rest-input) (regex-parse-on-repetition-operator input))
       (first (regex-tree-codes tree))
       ((mv ws &) (regex-parse-on-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (not (consp (regex-tree-codes ws))))
             (not (equal (car rest-input) (char-code #\?)))))
  :cases ((and (consp (regex-tree-codes
                       (mv-nth 0 (regex-parse-on-repetition-operator input))))
               (equal (car (regex-tree-codes
                            (mv-nth 0 (regex-parse-on-repetition-operator
                                       input))))
                      (char-code #\{))))
  :enable (car-of-rest-of-regex-parse-on-repetition-operator
           car-of-rest-of-regex-parse-on-counted-operator-when-no-ws)
  :prep-lemmas
  ((defruled car-of-input-of-regex-parse-on-ws-when-no-codes
     (b* (((mv tree rest-input) (regex-parse-on-ws input)))
       (implies (and (not (consp (regex-tree-codes tree)))
                     (nat-listp input))
                (equal (car input)
                       (car rest-input))))
     :enable rest-of-regex-parse-on-ws-when-no-codes)
   (defruled car-of-rest-of-regex-parse-on-counted-operator-when-no-ws
     (b* (((mv tree rest-input) (regex-parse-on-repetition-operator input))
          (first (regex-tree-codes tree))
          ((mv ws &) (regex-parse-on-ws rest-input)))
       (implies (and (not (fty::reserrp tree))
                     (not (and (consp (cdr first))
                               (equal (car (last first)) (char-code #\?))))
                     (consp first)
                     (equal (car first) (char-code #\{))
                     (not (consp (regex-tree-codes ws))))
                (not (equal (car rest-input) (char-code #\?)))))
     :enable (car-of-rest-of-regex-parse-on-ws-after-counted-operator
              car-of-input-of-regex-parse-on-ws-when-no-codes))))

(defruled regex-lazy-condition-p-of-regex-parse-on-operators
  (regex-lazy-condition-p
   (mv-nth 0 (regex-parse-on-repetition-*-ws-repetition-operator input)))
  :induct (regex-parse-on-repetition-*-ws-repetition-operator input)
  :expand ((regex-parse-on-repetition-*-ws-repetition-operator input)
           (regex-parse-on-repetition-*-ws-repetition-operator
            (mv-nth 1 (regex-parse-on-repetition-operator
                       (mv-nth 1 (regex-parse-on-ws input)))))
           (:free (tree trees) (regex-lazy-condition-p (cons tree trees))))
  :enable ((:induction regex-parse-on-repetition-*-ws-repetition-operator)
           regex-parse-on-group-ws-repetition-operator
           car-of-regex-tree-codes-of-regex-parse-on-repetition-operator
           rest-of-regex-parse-on-ws-when-no-codes
           car-of-rest-of-regex-parse-on-repetition-operator-when-no-ws
           car-of-rest-of-regex-parse-on-ws-after-counted-operator))

(defruled regex-tree-codes-of-regex-parse-off-option-question-mark
  (b* (((mv tree &) (regex-parse-off-option-question-mark input)))
    (equal (regex-tree-codes tree)
           (if (equal (car (nat-list-fix input)) (char-code #\?))
               (list (char-code #\?))
             nil)))
  :enable (regex-parse-off-option-question-mark
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled rest-of-regex-parse-off-option-question-mark
  (b* (((mv & rest-input) (regex-parse-off-option-question-mark input)))
    (equal rest-input
           (if (equal (car (nat-list-fix input)) (char-code #\?))
               (cdr (nat-list-fix input))
             (nat-list-fix input))))
  :enable (regex-parse-off-option-question-mark
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p)
  :expand (nat-list-fix input))

(defruled regex-tree-codes-of-regex-parse-off-option-ws-question-mark
  (b* (((mv tree &) (regex-parse-off-option-ws-question-mark input))
       ((mv ws rest) (regex-parse-off-ws input)))
    (equal (regex-tree-codes tree)
           (if (equal (car rest) (char-code #\?))
               (append (regex-tree-codes ws) (list (char-code #\?)))
             nil)))
  :enable (regex-parse-off-option-ws-question-mark
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           nfix-of-car-when-nat-listp))

(defruled rest-of-regex-parse-off-option-ws-question-mark
  (b* (((mv & rest-input) (regex-parse-off-option-ws-question-mark input))
       ((mv & rest) (regex-parse-off-ws input)))
    (equal rest-input
           (if (equal (car rest) (char-code #\?))
               (cdr rest)
             (nat-list-fix input))))
  :enable (regex-parse-off-option-ws-question-mark
           reserrp-of-parse-ichars-when-one-character
           rest-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p
           nfix-of-car-when-nat-listp))

(defruled start-and-end-of-regex-tree-codes-of-regex-parse-off-counted-operator
  (b* (((mv tree &) (regex-parse-off-counted-operator input))
       (codes (regex-tree-codes tree)))
    (implies (not (fty::reserrp tree))
             (and (consp codes)
                  (equal (car codes) (char-code #\{))
                  (equal (car (last codes)) (char-code #\})))))
  :enable (regex-parse-off-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(def-regex-tree-start regex-parse-off-repetition-operator)

(def-regex-tree-start regex-parse-off-ws)

(defruled car-of-rest-of-regex-parse-off-repetition-operator
  (b* (((mv tree rest-input) (regex-parse-off-repetition-operator input))
       (first (regex-tree-codes tree)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (not (and (consp first)
                            (equal (car first) (char-code #\{)))))
             (not (equal (car rest-input) (char-code #\?)))))
  :enable (regex-parse-off-repetition-operator
           regex-tree-codes-of-regex-parse-off-option-question-mark
           rest-of-regex-parse-off-option-question-mark
           regex-tree-codes-of-regex-parse-off-option-ws-question-mark
           rest-of-regex-parse-off-option-ws-question-mark
           start-and-end-of-regex-tree-codes-of-regex-parse-off-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-rest-of-regex-parse-off-ws-after-counted-operator
  (b* (((mv tree rest-input) (regex-parse-off-repetition-operator input))
       (first (regex-tree-codes tree))
       ((mv & rest) (regex-parse-off-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (consp first)
                  (equal (car first) (char-code #\{)))
             (not (equal (car rest) (char-code #\?)))))
  :enable (regex-parse-off-repetition-operator
           regex-tree-codes-of-regex-parse-off-option-question-mark
           rest-of-regex-parse-off-option-question-mark
           regex-tree-codes-of-regex-parse-off-option-ws-question-mark
           rest-of-regex-parse-off-option-ws-question-mark
           start-and-end-of-regex-tree-codes-of-regex-parse-off-counted-operator
           reserrp-of-parse-ichars-when-one-character
           tree->string-of-parse-ichars-when-one-character
           abnf::nat-match-insensitive-char-p))

(defruled car-of-rest-of-regex-parse-off-repetition-operator-when-no-ws
  (b* (((mv tree rest-input) (regex-parse-off-repetition-operator input))
       (first (regex-tree-codes tree))
       ((mv ws &) (regex-parse-off-ws rest-input)))
    (implies (and (not (fty::reserrp tree))
                  (not (and (consp (cdr first))
                            (equal (car (last first)) (char-code #\?))))
                  (not (consp (regex-tree-codes ws))))
             (not (equal (car rest-input) (char-code #\?)))))
  :cases ((and (consp (regex-tree-codes
                       (mv-nth 0 (regex-parse-off-repetition-operator input))))
               (equal (car (regex-tree-codes
                            (mv-nth 0 (regex-parse-off-repetition-operator
                                       input))))
                      (char-code #\{))))
  :enable (car-of-rest-of-regex-parse-off-repetition-operator
           car-of-rest-of-regex-parse-off-counted-operator-when-no-ws)
  :prep-lemmas
  ((defruled car-of-input-of-regex-parse-off-ws-when-no-codes
     (b* (((mv tree rest-input) (regex-parse-off-ws input)))
       (implies (and (not (consp (regex-tree-codes tree)))
                     (nat-listp input))
                (equal (car input)
                       (car rest-input))))
     :enable rest-of-regex-parse-off-ws-when-no-codes)
   (defruled car-of-rest-of-regex-parse-off-counted-operator-when-no-ws
     (b* (((mv tree rest-input) (regex-parse-off-repetition-operator input))
          (first (regex-tree-codes tree))
          ((mv ws &) (regex-parse-off-ws rest-input)))
       (implies (and (not (fty::reserrp tree))
                     (not (and (consp (cdr first))
                               (equal (car (last first)) (char-code #\?))))
                     (consp first)
                     (equal (car first) (char-code #\{))
                     (not (consp (regex-tree-codes ws))))
                (not (equal (car rest-input) (char-code #\?)))))
     :enable (car-of-rest-of-regex-parse-off-ws-after-counted-operator
              car-of-input-of-regex-parse-off-ws-when-no-codes))))

(defruled regex-lazy-condition-p-of-regex-parse-off-operators
  (regex-lazy-condition-p
   (mv-nth 0 (regex-parse-off-repetition-*-ws-repetition-operator input)))
  :induct (regex-parse-off-repetition-*-ws-repetition-operator input)
  :expand ((regex-parse-off-repetition-*-ws-repetition-operator input)
           (regex-parse-off-repetition-*-ws-repetition-operator
            (mv-nth 1 (regex-parse-off-repetition-operator
                       (mv-nth 1 (regex-parse-off-ws input)))))
           (:free (tree trees) (regex-lazy-condition-p (cons tree trees))))
  :enable ((:induction regex-parse-off-repetition-*-ws-repetition-operator)
           regex-parse-off-group-ws-repetition-operator
           car-of-regex-tree-codes-of-regex-parse-off-repetition-operator
           rest-of-regex-parse-off-ws-when-no-codes
           car-of-rest-of-regex-parse-off-repetition-operator-when-no-ws
           car-of-rest-of-regex-parse-off-ws-after-counted-operator))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rest of the input of the functions for patterns.

(std::defret-mutual scalar-value-listp-of-rest-of-regex-parse-patterns
  (defret scalar-value-listp-of-rest-of-regex-parse-alternation
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-alternation input x)))))
    :fn regex-parse-alternation)
  (defret scalar-value-listp-of-rest-of-regex-parse-alternation-rest
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-alternation-rest input x)))))
    :fn regex-parse-alternation-rest)
  (defret scalar-value-listp-of-rest-of-regex-parse-concatenation
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-concatenation input x)))))
    :fn regex-parse-concatenation)
  (defret scalar-value-listp-of-rest-of-regex-parse-items
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-items input x)))))
    :fn regex-parse-items)
  (defret scalar-value-listp-of-rest-of-regex-parse-item
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-item input x)))))
    :fn regex-parse-item)
  (defret scalar-value-listp-of-rest-of-regex-parse-repetition
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-repetition input x)))))
    :fn regex-parse-repetition)
  (defret scalar-value-listp-of-rest-of-regex-parse-atom
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-atom input x)))))
    :fn regex-parse-atom)
  (defret scalar-value-listp-of-rest-of-regex-parse-group
    (implies (unicode::scalar-value-listp input)
             (unicode::scalar-value-listp rest-input))
    :hints ('(:expand ((:free (x) (regex-parse-group input x)))))
    :fn regex-parse-group)
  :mutual-recursion regex-parse-patterns)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-theory (disable scalar-value-listp-of-rest-of-regex-parse-class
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
                    scalar-value-listp-of-rest-of-regex-parse-group))
