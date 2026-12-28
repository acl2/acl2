; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../side-conditions")
(include-book "../../parser")
(include-book "grammar-recognizer")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A comparison of the side conditions of the grammar that say
; how a text is read, as predicates on trees
; (the function regex-pattern-tree-p of the book side-conditions),
; with the parser of the patterns (the function regex-parse
; of the book parser).  The crate is not run here
; (see README.md in this directory).
;
; The first tool finds all the trees of a text under the grammar,
; from the rule pattern (the function regex-harness-trees):
; it tries every alternative of every rule
; and every number of repetitions, and applies no side condition.
; The number of the trees of a text can double with each character,
; so the tool is for short texts.
;
; The second makes random short texts from the characters
; with which a text has several trees
; (the function regex-harness-short-text);
; every other text starts with (?x), so that the flag x is on.
;
; The third compares (the function regex-harness-side-conditions-compare).
; For each text it checks these things:
;
; - every tree that the first tool finds is a tree of the rule pattern
;   of the grammar, and its terminals are the text;
; - if the parser returns a tree, that tree is the only one of them
;   that meets the side conditions;
; - if the parser returns no tree, none of them meets the side conditions.
;
; A fourth tool says, for each of the ten functions of the book
; side-conditions that state a condition, for how many texts
; that condition is needed
; (the function regex-harness-side-conditions-needed):
; the texts with a tree that breaks that condition and no other one,
; so that without the condition the text would have that tree too.
;
; A fifth tool reads a file of texts that the program
; of the directory regex-driver wrote, as the other comparisons do,
; and checks that every tree that the parser returns for a text
; of the file meets the side conditions
; (the function regex-harness-side-conditions-file).
; These texts are longer, and their other trees are not looked for.
;
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; All the trees.  A result is a pair of what was found
; at the start of the input and of the rest of the input.

; The rest of INPUT after the characters CHARS, or :none.

(defun regex-harness-trees-after-chars (chars insensitive input)
  (cond ((endp chars) input)
        ((and (consp input)
              (regex-harness-grammar-char-is (car input)
                                             (car chars)
                                             insensitive))
         (regex-harness-trees-after-chars (cdr chars) insensitive (cdr input)))
        (t :none)))

(defun regex-harness-trees-after-nats (nats input)
  (cond ((endp nats) input)
        ((and (consp input)
              (equal (car input) (car nats)))
         (regex-harness-trees-after-nats (cdr nats) (cdr input)))
        (t :none)))

; The leaf of the characters of INPUT before REST, as the only result,
; or no result if REST is :none.

(defun regex-harness-trees-leaf (input rest)
  (and (not (eq rest :none))
       (list (cons (abnf::tree-leafterm
                    (take (- (len input) (len rest)) input))
                   rest))))

; Each list of branches of RESULTS made a tree of the rule NAME,
; or a tree of no rule if NAME is nil.

(defun regex-harness-trees-wrap (name results)
  (if (endp results)
      nil
    (cons (cons (abnf::tree-nonleaf (and name (abnf::rulename name))
                                    (car (car results)))
                (cdr (car results)))
          (regex-harness-trees-wrap name (cdr results)))))

; FIRST put before what each of RESULTS found.

(defun regex-harness-trees-prepend (first results)
  (if (endp results)
      nil
    (cons (cons (cons first (car (car results)))
                (cdr (car results)))
          (regex-harness-trees-prepend first (cdr results)))))

(mutual-recursion

 ; The trees of the rule NAME.

 (defun regex-harness-trees-rule (name input)
   (regex-harness-trees-wrap
    name
    (regex-harness-trees-alternation
     (abnf::lookup-rulename (abnf::rulename name) *regex-grammar*)
     input)))

 ; The lists of branches of the alternatives.

 (defun regex-harness-trees-alternation (alternation input)
   (if (endp alternation)
       nil
     (append (regex-harness-trees-concatenation (car alternation) input)
             (regex-harness-trees-alternation (cdr alternation) input))))

 ; The lists of branches of a concatenation:
 ; a list of trees for each of its repetitions.

 (defun regex-harness-trees-concatenation (concatenation input)
   (if (endp concatenation)
       (list (cons nil input))
     (regex-harness-trees-concatenation-rest
      (regex-harness-trees-repetition (car concatenation) input)
      (cdr concatenation))))

 (defun regex-harness-trees-concatenation-rest (firsts concatenation)
   (if (endp firsts)
       nil
     (append (regex-harness-trees-prepend
              (car (car firsts))
              (regex-harness-trees-concatenation concatenation
                                                 (cdr (car firsts))))
             (regex-harness-trees-concatenation-rest (cdr firsts)
                                                     concatenation))))

 ; The lists of trees of a repetition.

 (defun regex-harness-trees-repetition (repetition input)
   (b* ((range (abnf::repetition->range repetition))
        (max (abnf::repeat-range->max range)))
     (regex-harness-trees-repeat (abnf::repetition->element repetition)
                                 (abnf::repeat-range->min range)
                                 (and (eq (acl2::nati-kind max) :finite)
                                      (acl2::nati-finite->get max))
                                 input)))

 ; The lists of at least MIN and at most MAX trees of ELEMENT
 ; (MAX is nil if there is no bound).
 ; A tree that takes no character is the last one of its list.

 (defun regex-harness-trees-repeat (element min max input)
   (b* ((none (and (zp min) (list (cons nil input))))
        ((when (and max (zp max))) none))
     (append none
             (regex-harness-trees-repeat-rest
              (regex-harness-trees-element element input)
              element
              (if (zp min) 0 (- min 1))
              (and max (- max 1))
              (len input)))))

 (defun regex-harness-trees-repeat-rest (firsts element min max length)
   (cond ((endp firsts) nil)
         ((<= length (len (cdr (car firsts))))
          (append (and (zp min)
                       (list (cons (list (car (car firsts)))
                                   (cdr (car firsts)))))
                  (regex-harness-trees-repeat-rest (cdr firsts)
                                                   element min max length)))
         (t (append (regex-harness-trees-prepend
                     (car (car firsts))
                     (regex-harness-trees-repeat element min max
                                                 (cdr (car firsts))))
                    (regex-harness-trees-repeat-rest (cdr firsts)
                                                     element min max
                                                     length)))))

 ; The trees of an element.

 (defun regex-harness-trees-element (element input)
   (case (abnf::element-kind element)
     (:rulename
      (regex-harness-trees-rule
       (abnf::rulename->get (abnf::element-rulename->get element))
       input))
     (:group
      (regex-harness-trees-wrap
       nil
       (regex-harness-trees-alternation (abnf::element-group->get element)
                                        input)))
     (:option
      (cons (cons (abnf::tree-nonleaf nil nil) input)
            (regex-harness-trees-wrap
             nil
             (regex-harness-trees-alternation
              (abnf::element-option->get element)
              input))))
     (:char-val
      (b* ((char-val (abnf::element-char-val->get element)))
        (regex-harness-trees-leaf
         input
         (abnf::char-val-case
          char-val
          :sensitive (regex-harness-trees-after-chars
                      (coerce char-val.get 'list) nil input)
          :insensitive (regex-harness-trees-after-chars
                        (coerce char-val.get 'list) t input)))))
     (:num-val
      (b* ((num-val (abnf::element-num-val->get element)))
        (regex-harness-trees-leaf
         input
         (abnf::num-val-case
          num-val
          :direct (regex-harness-trees-after-nats num-val.get input)
          :range (if (and (consp input)
                          (<= num-val.min (car input))
                          (<= (car input) num-val.max))
                     (cdr input)
                   :none)))))
     (t (er hard? 'regex-harness-trees "Prose: ~x0." element)))))

; The trees of RESULTS that take all the input.

(defun regex-harness-trees-whole (results)
  (cond ((endp results) nil)
        ((consp (cdr (car results)))
         (regex-harness-trees-whole (cdr results)))
        (t (cons (car (car results))
                 (regex-harness-trees-whole (cdr results))))))

; All the trees of the rule pattern whose terminals are NATS.

(defun regex-harness-trees (nats)
  (regex-harness-trees-whole (regex-harness-trees-rule "pattern" nats)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Random short texts.  The parts are the characters and the pairs
; of characters with which a text has several trees
; or with which the side conditions decide:
; white space and comments, the flag x,
; the operators of repetitions and the question mark,
; and what a bracketed class is made of.

(defconst *regex-harness-short-parts*
  (list "a" "a" "b" "-" "-" "-" "]" "]" "[" "[" "^" "&" "&&" "~~" "--"
        ":" "[:" ":]" "alpha" "[:alpha:]" "[[:alpha:]]" "[:^alpha:]"
        "?" "?" "*" "+" "{" "}" "{1}" "{1,2}" "{ 1 }" "{1 , 2 }" ","
        "1" "(" ")" "|" "\\" "\\d" "\\x" "\\pL" "#" "#" " " " "
        (coerce (list #\Newline) 'string) "x" "(?x)" "(?-x)" "(?x:" "(?:"
        "p" "{a}" "=" "\\b" "\\b{" "start" "\\#" "\\ " "\\-" "\\]"))

; A text of COUNT parts.

(defun regex-harness-short-text (count rng)
  (b* (((when (zp count)) (mv nil rng))
       (rng (regex-harness-grammar-random rng))
       (part (nth (regex-harness-grammar-below
                   (len *regex-harness-short-parts*) rng)
                  *regex-harness-short-parts*))
       ((mv nats rng) (regex-harness-short-text (- count 1) rng)))
    (mv (append (regex-harness-grammar-codes part) nats) rng)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The trees of a list that are trees of the grammar for the text NATS,
; and those of them that meet the side conditions.

(defun regex-harness-trees-of-grammar (trees nats)
  (cond ((endp trees) nil)
        ((and (regex-cst-matchp (car trees) "pattern")
              (equal (abnf::tree->string (car trees)) nats))
         (cons (car trees)
               (regex-harness-trees-of-grammar (cdr trees) nats)))
        (t (regex-harness-trees-of-grammar (cdr trees) nats))))

(defun regex-harness-trees-read (trees)
  (cond ((endp trees) nil)
        ((regex-pattern-tree-p (car trees))
         (cons (car trees) (regex-harness-trees-read (cdr trees))))
        (t (regex-harness-trees-read (cdr trees)))))

; COUNTS is a list of seven numbers: the texts for which the parser
; returns a tree, which is the only tree that meets the side conditions,
; and those for which it is not, which are errors;
; the texts for which the parser returns no tree,
; of which no tree meets the side conditions,
; and those of which some tree does, which are errors;
; the texts with a tree that is not of the grammar for the text,
; which are errors; the texts with two or more trees;
; and the largest number of trees of a text.

(defun regex-harness-side-conditions-text (number nats counts)
  (b* ((all (regex-harness-trees nats))
       (trees (regex-harness-trees-of-grammar all nats))
       (counts (if (equal (len trees) (len all))
                   counts
                 (prog2$
                  (cw "~x0: a tree is not of the grammar for ~x1.~%"
                      number nats)
                  (regex-harness-grammar-count 4 counts))))
       (counts (if (consp (cdr trees))
                   (regex-harness-grammar-count 5 counts)
                 counts))
       (counts (update-nth 6 (max (len trees) (nth 6 counts)) counts))
       (read (regex-harness-trees-read trees))
       (parsed (regex-parse nats))
       ((when (fty::reserrp parsed))
        (if (endp read)
            (regex-harness-grammar-count 2 counts)
          (prog2$
           (cw "~x0: not parsed, and ~x1 of the ~x2 trees ~
                meet the side conditions: ~x3.~%"
               number (len read) (len trees) nats)
           (regex-harness-grammar-count 3 counts))))
       ((when (equal read (list parsed)))
        (regex-harness-grammar-count 0 counts)))
    (prog2$
     (cw "~x0: parsed, and ~x1 of the ~x2 trees meet the side conditions~s3: ~
          ~x4.~%"
         number (len read) (len trees)
         (if (member-equal parsed read)
             ""
           ", not the tree of the parser")
         nats)
     (regex-harness-grammar-count 1 counts))))

(defun regex-harness-side-conditions-texts (number count parts rng counts)
  (b* (((when (<= count number)) counts)
       (rng (regex-harness-grammar-random rng))
       (length (+ 1 (regex-harness-grammar-below parts rng)))
       ((mv nats rng) (regex-harness-short-text length rng))
       (nats (if (evenp number)
                 nats
               (append (regex-harness-grammar-codes "(?x)") nats)))
       (counts (regex-harness-side-conditions-text number nats counts)))
    (regex-harness-side-conditions-texts (+ 1 number) count parts rng
                                         counts)))

; Compare on COUNT random texts of at most PARTS parts each,
; every other one after (?x).
; For example:
;   (regex-harness-side-conditions-compare 1 100000 6)
; The first argument starts the pseudorandom choices.
; It prints a line for each error, and the numbers.

(defun regex-harness-side-conditions-compare (seed count parts)
  (b* ((counts (regex-harness-side-conditions-texts
                0 count parts (+ 1 (* 2 (nfix seed)))
                (make-list 7 :initial-element 0))))
    (cw "Parsed: ~x0 texts of which the tree of the parser is the only one ~
         that meets the side conditions, ~x1 others.~%~
         Not parsed: ~x2 texts of which no tree meets the side conditions, ~
         ~x3 others.~%~
         Texts with a tree that is not of the grammar for the text: ~x4.~%~
         Texts with two or more trees: ~x5; the most trees of a text: ~x6.~%"
        (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
        (nth 4 counts) (nth 5 counts) (nth 6 counts))))

; The same check on the texts of a list, each a list of scalar values.

(defun regex-harness-side-conditions-list (number texts counts)
  (if (endp texts)
      counts
    (regex-harness-side-conditions-list
     (+ 1 number)
     (cdr texts)
     (regex-harness-side-conditions-text number (car texts) counts))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conditions that a tree breaks.
; A condition is named by a keyword, one for each of the ten functions
; of the book side-conditions that state a condition.

(defconst *regex-harness-condition-names*
  '(:ws :sp :bare :comment :lazy :class-start :class-operator :ascii-class
    :item :range))

; The conditions of its rule that a tree breaks,
; as the function regex-rule-conditions-p has them.

(defun regex-harness-broken-of-rule (tree x after)
  (cond ((regex-tree-rule-p tree "ws")
         (and (not (regex-ws-condition-p tree x after)) '(:ws)))
        ((regex-tree-rule-p tree "sp")
         (and (not (regex-sp-condition-p after)) '(:sp)))
        ((regex-tree-rule-p tree "comment")
         (and (not (regex-comment-condition-p tree after)) '(:comment)))
        ((or (regex-tree-rule-p tree "literal")
             (regex-tree-rule-p tree "class-literal")
             (regex-tree-rule-p tree "range-end-literal")
             (regex-tree-rule-p tree "one-letter-name")
             (regex-tree-rule-p tree "property-character"))
         (and (not (regex-bare-condition-p tree x)) '(:bare)))
        ((regex-tree-rule-p tree "repetition")
         (and (not (regex-lazy-condition-p (regex-tree-part tree 1)))
              '(:lazy)))
        ((regex-tree-rule-p tree "class")
         (and (not (regex-class-start-condition-p tree)) '(:class-start)))
        ((regex-unit-with-ws-p tree)
         (and (not (regex-item-condition-p tree x after)) '(:item)))
        ((regex-tree-rule-p tree "class-unit")
         (append (and (not (regex-class-operator-condition-p tree after))
                      '(:class-operator))
                 (and (not (regex-ascii-class-condition-p tree))
                      '(:ascii-class))
                 (and (not (regex-range-condition-p tree x after))
                      '(:range))))
        (t nil)))

; The conditions that a tree and the trees inside it break.
; The three functions go through the trees with the state of the flag x
; as the function regex-side-conditions-p does,
; but they do not stop at the first condition that a tree breaks.
; They return the names of the conditions, each once,
; and the state of the flag x after the trees.

(mutual-recursion

 (defun regex-harness-broken (tree x after)
   (abnf::tree-case
    tree
    :leafterm (mv nil x)
    :leafrule (mv nil x)
    :nonleaf
    (b* ((names (regex-harness-broken-of-rule tree x after))
         ((mv more new-x)
          (regex-harness-broken-list-list tree.branches x after))
         (names (union-equal names more)))
      (cond ((regex-tree-rule-p tree "group") (mv names x))
            ((regex-tree-rule-p tree "set-flags")
             (mv names (regex-x-after-set-flags tree x)))
            ((regex-tree-rule-p tree "flags")
             (mv names (regex-x-after-flags (regex-tree-codes tree) x)))
            (t (mv names new-x))))))

 (defun regex-harness-broken-list (trees x after)
   (b* (((when (endp trees)) (mv nil x))
        ((mv names x1)
         (regex-harness-broken
          (car trees) x (append (regex-tree-list-codes (cdr trees)) after)))
        ((mv more x2) (regex-harness-broken-list (cdr trees) x1 after)))
     (mv (union-equal names more) x2)))

 (defun regex-harness-broken-list-list (treess x after)
   (b* (((when (endp treess)) (mv nil x))
        ((mv names x1)
         (regex-harness-broken-list
          (car treess)
          x
          (append (regex-tree-list-list-codes (cdr treess)) after)))
        ((mv more x2)
         (regex-harness-broken-list-list (cdr treess) x1 after)))
     (mv (union-equal names more) x2))))

; The conditions that some tree of a list breaks alone:
; the tree breaks that condition and no other one.
; ERRORS counts the trees for which these functions and the function
; regex-pattern-tree-p do not agree on whether the tree breaks a condition.
; The trees are trees of the rule pattern of the grammar.

(defun regex-harness-broken-alone (trees names errors)
  (b* (((when (endp trees)) (mv names errors))
       ((mv broken &) (regex-harness-broken (car trees) nil nil))
       (errors (if (iff broken (not (regex-pattern-tree-p (car trees))))
                   errors
                 (+ 1 errors)))
       (names (if (and (consp broken) (endp (cdr broken)))
                  (add-to-set-equal (car broken) names)
                 names)))
    (regex-harness-broken-alone (cdr trees) names errors)))

; COUNTS has a number for each name: add one for each name of NAMES.

(defun regex-harness-needed-count (names counts)
  (if (endp counts)
      nil
    (cons (cons (caar counts)
                (if (member-eq (caar counts) names)
                    (+ 1 (cdar counts))
                  (cdar counts)))
          (regex-harness-needed-count names (cdr counts)))))

(defun regex-harness-needed-texts (number count parts rng counts errors)
  (b* (((when (<= count number)) (mv counts errors))
       (rng (regex-harness-grammar-random rng))
       (length (+ 1 (regex-harness-grammar-below parts rng)))
       ((mv nats rng) (regex-harness-short-text length rng))
       (nats (if (evenp number)
                 nats
               (append (regex-harness-grammar-codes "(?x)") nats)))
       ((mv names errors)
        (regex-harness-broken-alone (regex-harness-trees nats) nil errors)))
    (regex-harness-needed-texts (+ 1 number) count parts rng
                                (regex-harness-needed-count names counts)
                                errors)))

; For how many texts each condition is needed,
; on the texts of the comparison with the same three arguments.
; For example:
;   (regex-harness-side-conditions-needed 1 100000 8)
; For each condition it prints the number of the texts with a tree
; that breaks that condition alone.

(defun regex-harness-side-conditions-needed (seed count parts)
  (b* (((mv counts errors)
        (regex-harness-needed-texts
         0 count parts (+ 1 (* 2 (nfix seed)))
         (pairlis$ *regex-harness-condition-names*
                   (make-list (len *regex-harness-condition-names*)
                              :initial-element 0))
         0)))
    (cw "Texts with a tree that breaks one condition alone, ~
         for each condition: ~x0.~%~
         Trees for which this tool and the predicate do not agree: ~x1.~%"
        counts errors)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The trees of the parser for the texts of a file.
; An object of the file that is a list of a number, a list of scalar
; values and more is of a text; any other object is passed over.
; YES and NO count the trees that meet the side conditions
; and those that do not, which are errors.

(defun regex-harness-side-conditions-objects (channel yes no state)
  (declare (xargs :stobjs state))
  (b* (((mv eof object state) (read-object channel state))
       ((when eof) (mv yes no state))
       ((unless (and (consp object)
                     (natp (car object))
                     (consp (cdr object))
                     (nat-listp (cadr object))))
        (regex-harness-side-conditions-objects channel yes no state))
       (tree (regex-parse (cadr object)))
       ((when (fty::reserrp tree))
        (regex-harness-side-conditions-objects channel yes no state))
       ((when (regex-pattern-tree-p tree))
        (regex-harness-side-conditions-objects channel (+ 1 yes) no state)))
    (prog2$
     (cw "~x0: the tree of the parser does not meet the side conditions.~%"
         (car object))
     (regex-harness-side-conditions-objects channel yes (+ 1 no) state))))

; Check the texts of a file.  For example:
;   (regex-harness-side-conditions-file "/data/regex-texts-seed1.lsp" state)
; It prints a line for each error, and the two numbers.

(defun regex-harness-side-conditions-file (filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-input-channel filename :object state))
       ((unless channel)
        (prog2$ (er hard? 'regex-harness-side-conditions-file
                    "Cannot read ~x0." filename)
                state))
       ((mv yes no state)
        (regex-harness-side-conditions-objects channel 0 0 state))
       (state (close-input-channel channel state))
       (- (cw "Trees of the parser: ~x0 meet the side conditions, ~
               ~x1 do not.~%"
              yes no)))
    state))
