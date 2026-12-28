; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../grammar")

(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the comparison of the grammar of the patterns
; (the constant *regex-grammar* of the book grammar)
; with the parser of the crate regex-syntax
; (see README.md in this directory).  It has three tools.
;
; The first says whether a list of scalar values has a tree
; under the grammar, from the rule pattern
; (the function regex-harness-grammar-accepts).
; It finds, for a rule and a place in the list,
; all the places where a tree of the rule that starts there can end,
; and keeps them, so that each rule is tried once at each place;
; this ends for a grammar in which no rule can start with itself.
; It applies six of the side conditions of the grammar,
; which are those that say how the text is read:
; without them a text can have a tree that is not how
; the parser of the crate reads it, and that parser may reject it.
; Three are about the flag x, and the tool has a mode for them:
;
;   :off  the rule ws matches only the empty list,
;         as where the flag x is off [SC1];
;   :on   the rules literal, class-literal, range-end-literal,
;         one-letter-name and property-character do not match
;         a character of the rule white-space or the character "#",
;         as where the flag x is on [SC2], and the rule comment
;         matches only up to the first line feed
;         or to the end of the list [SC3];
;   :any  the grammar as it is.
;
; In every mode, the rule class-negation is empty only
; if no "^" follows, and the rule class-start matches all the hyphens
; that are there, and is empty only if no "]" follows [SC11];
; and the rule class-unit matches nothing where two characters
; are an operator of a class [SC12].
; In the modes :off and :on, where an item of a class and a hyphen
; are the start of a range by [SC14], the rule class-unit matches
; only a range, and elsewhere it does not match one.
;
; The mode of a text is :off if the text does not have the letter x,
; without which nothing can set the flag;
; :on if the text starts with (?x) and has no other letter x,
; so that the flag is on in all that follows;
; and otherwise :any (the function regex-harness-grammar-mode).
; So for the texts of the first two kinds the tool decides whether
; the text has a tree that meets those six side conditions.
; The side conditions [SC4] and [SC13] also say how a text is read;
; the tool does not apply them: each chooses between two trees
; of the same characters, so that it does not change
; which texts have a tree.  The other eight are those
; for which the parser of the crate has errors of kinds of their own
; (the constant *regex-harness-grammar-kinds*).
;
; The second tool writes random texts made from the rules of the grammar
; (the function regex-harness-grammar-sentences), for the program
; of the directory regex-driver to give them to the parser of the crate.
;
; The third reads what that program writes, one object for each text,
;
;   (number (scalar ...) verdict)
;
; where verdict is :accepted if the parser of the crate accepts the text
; and otherwise the name of the kind of its error, a string,
; and compares (the function regex-harness-grammar-compare):
; a text that the parser accepts must have a tree;
; and a text of the mode :off or :on that has a tree
; and that the parser rejects must be rejected
; with an error of one of those kinds.
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A place in a text is a pair of its index and the rest of the text
; from there.  A set of places is a list in increasing order.

(defun regex-harness-grammar-next (pos)
  (cons (+ 1 (car pos)) (cddr pos)))

(defun regex-harness-grammar-union (xs ys)
  (cond ((endp xs) ys)
        ((endp ys) xs)
        ((< (caar xs) (caar ys))
         (cons (car xs) (regex-harness-grammar-union (cdr xs) ys)))
        ((< (caar ys) (caar xs))
         (cons (car ys) (regex-harness-grammar-union xs (cdr ys))))
        (t (cons (car xs)
                 (regex-harness-grammar-union (cdr xs) (cdr ys))))))

(defun regex-harness-grammar-difference (xs ys)
  (cond ((endp xs) nil)
        ((endp ys) xs)
        ((< (caar xs) (caar ys))
         (cons (car xs) (regex-harness-grammar-difference (cdr xs) ys)))
        ((< (caar ys) (caar xs))
         (regex-harness-grammar-difference xs (cdr ys)))
        (t (regex-harness-grammar-difference (cdr xs) (cdr ys)))))

; The place after the characters CHARS of a string of the grammar,
; if they are at the place POS, and otherwise nil.

(defun regex-harness-grammar-char-is (nat char insensitive)
  (or (equal nat (char-code char))
      (and insensitive
           (or (equal nat (char-code (acl2::char-upcase char)))
               (equal nat (char-code (acl2::char-downcase char)))))))

(defun regex-harness-grammar-after-chars (chars insensitive pos)
  (cond ((endp chars) pos)
        ((and (consp (cdr pos))
              (regex-harness-grammar-char-is (cadr pos)
                                             (car chars)
                                             insensitive))
         (regex-harness-grammar-after-chars (cdr chars)
                                            insensitive
                                            (regex-harness-grammar-next pos)))
        (t nil)))

(defun regex-harness-grammar-after-nats (nats pos)
  (cond ((endp nats) pos)
        ((and (consp (cdr pos))
              (equal (cadr pos) (car nats)))
         (regex-harness-grammar-after-nats (cdr nats)
                                           (regex-harness-grammar-next pos)))
        (t nil)))

; The place after the first line feed from POS, or the end of the text.

(defun regex-harness-grammar-after-line (pos)
  (cond ((atom (cdr pos)) pos)
        ((equal (cadr pos) 10) (regex-harness-grammar-next pos))
        (t (regex-harness-grammar-after-line
            (regex-harness-grammar-next pos)))))

; The table of a grammar: the number of its rules, and a fast alist
; from the name of each rule to its number and its alternation.

(defun regex-harness-grammar-entries (rules number)
  (b* (((when (endp rules)) nil)
       (rule (car rules))
       (name (abnf::rulename->get (abnf::rule->name rule)))
       (rest (regex-harness-grammar-entries (cdr rules) (+ 1 number)))
       ((when (or (abnf::rule->incremental rule)
                  (assoc-equal name rest)))
        (er hard? 'regex-harness-grammar "Two rules for ~x0." name)))
    (cons (cons name (cons number (abnf::rule->definiens rule)))
          rest)))

(defun regex-harness-grammar-table (rules)
  (cons (len rules)
        (make-fast-alist (regex-harness-grammar-entries rules 0))))

(defconst *regex-harness-grammar-bare-rules*
  '("literal" "class-literal" "range-end-literal" "one-letter-name"
    "property-character"))

; Of the places ENDS where a tree of the rule class-negation
; or of the rule class-start that starts at the place POS can end,
; those that the side condition [SC11] allows.

(defun regex-harness-grammar-not-before-hyphen (ends)
  (cond ((endp ends) nil)
        ((and (consp (cdar ends))
              (equal (cadar ends) (char-code #\-)))
         (regex-harness-grammar-not-before-hyphen (cdr ends)))
        (t (cons (car ends)
                 (regex-harness-grammar-not-before-hyphen (cdr ends))))))

(defun regex-harness-grammar-not-empty (ends pos)
  (if (and (consp ends)
           (equal (caar ends) (car pos)))
      (cdr ends)
    ends))

(defun regex-harness-grammar-start-ends (name ends pos)
  (b* ((next (and (consp (cdr pos)) (cadr pos))))
    (cond ((equal name "class-negation")
           (if (equal next (char-code #\^))
               (regex-harness-grammar-not-empty ends pos)
             ends))
          ((equal name "class-start")
           (if (equal next (char-code #\]))
               (regex-harness-grammar-not-empty ends pos)
             (regex-harness-grammar-not-before-hyphen ends)))
          (t ends))))

; Whether one of the operators of a class is at the place POS,
; where by the side condition [SC12] no item of the class starts.

(defun regex-harness-grammar-operator-p (pos)
  (and (consp (cdr pos))
       (consp (cddr pos))
       (equal (cadr pos) (caddr pos))
       (member (cadr pos)
               (list (char-code #\&) (char-code #\-) (char-code #\~)))
       t))

; The character that comes next after the hyphen of a class,
; for the side condition [SC14]; POS is the place after the hyphen.
; In the mode :on it is the first character that is not white space,
; with one "#" passed over before it.  If there is none,
; it is the character at POS, or nil at the end of the text,
; as in the function peek_space of the crate.

(defun regex-harness-grammar-in-ranges (nat alternation)
  (b* (((when (endp alternation)) nil)
       (element (abnf::repetition->element (car (car alternation))))
       (num-val (and (eq (abnf::element-kind element) :num-val)
                     (abnf::element-num-val->get element))))
    (or (and num-val
             (abnf::num-val-case
              num-val
              :direct (equal num-val.get (list nat))
              :range (and (<= num-val.min nat)
                          (<= nat num-val.max))))
        (regex-harness-grammar-in-ranges nat (cdr alternation)))))

(defun regex-harness-grammar-white-space-p (nat table)
  (regex-harness-grammar-in-ranges
   nat (cddr (hons-get "white-space" (cdr table)))))

(defun regex-harness-grammar-after-white-space (pos table)
  (if (and (consp (cdr pos))
           (regex-harness-grammar-white-space-p (cadr pos) table))
      (regex-harness-grammar-after-white-space
       (regex-harness-grammar-next pos) table)
    pos))

(defun regex-harness-grammar-after-hyphen (pos mode table)
  (b* (((unless (eq mode :on))
        (and (consp (cdr pos)) (cadr pos)))
       (pos1 (regex-harness-grammar-after-white-space pos table))
       (pos2 (if (and (consp (cdr pos1))
                      (equal (cadr pos1) (char-code #\#)))
                 (regex-harness-grammar-after-white-space
                  (regex-harness-grammar-next pos1) table)
               pos1)))
    (if (consp (cdr pos2))
        (cadr pos2)
      (and (consp (cdr pos)) (cadr pos)))))

; The alternatives of an alternation that are not the rule NAME alone.

(defun regex-harness-grammar-without-rule (alternation name)
  (b* (((when (endp alternation)) nil)
       (concatenation (car alternation))
       (element (and (consp concatenation)
                     (endp (cdr concatenation))
                     (abnf::repetition->element (car concatenation))))
       (rest (regex-harness-grammar-without-rule (cdr alternation) name)))
    (if (and element
             (eq (abnf::element-kind element) :rulename)
             (equal (abnf::rulename->get
                     (abnf::element-rulename->get element))
                    name))
        rest
      (cons concatenation rest))))

; MEMO is a fast alist from the number of a rule and the index of a place,
; as one number, to the set of the places where a tree of the rule
; that starts at the place can end.

(mutual-recursion

 (defun regex-harness-grammar-rule-ends (name pos mode table memo)
   (b* ((entry (cdr (hons-get name (cdr table))))
        ((unless entry)
         (prog2$ (er hard? 'regex-harness-grammar "No rule ~x0." name)
                 (mv nil memo)))
        ((when (and (eq mode :off)
                    (equal name "ws")))
         (mv (list pos) memo))
        ((when (and (eq mode :on)
                    (equal name "comment")))
         (mv (and (consp (cdr pos))
                  (equal (cadr pos) (char-code #\#))
                  (list (regex-harness-grammar-after-line
                         (regex-harness-grammar-next pos))))
             memo))
        (key (+ (car entry) (* (car table) (car pos))))
        (found (hons-get key memo))
        ((when found) (mv (cdr found) memo))
        ((mv bare memo)
         (if (and (eq mode :on)
                  (member-equal name *regex-harness-grammar-bare-rules*))
             (if (and (consp (cdr pos))
                      (equal (cadr pos) (char-code #\#)))
                 (mv t memo)
               (b* (((mv ends memo)
                     (regex-harness-grammar-rule-ends
                      "white-space" pos mode table memo)))
                 (mv (consp ends) memo)))
           (mv nil memo)))
        (unit (and (equal name "class-unit")
                   (not (eq mode :any))))
        ((mv range memo)
         (if unit
             (regex-harness-grammar-range-p pos mode table memo)
           (mv nil memo)))
        ((mv ends memo)
         (cond ((or bare
                    (and (equal name "class-unit")
                         (regex-harness-grammar-operator-p pos)))
                (mv nil memo))
               (range (regex-harness-grammar-rule-ends
                       "class-range" pos mode table memo))
               (unit (regex-harness-grammar-alternation-ends
                      (regex-harness-grammar-without-rule
                       (cdr entry) "class-range")
                      pos mode table memo))
               (t (regex-harness-grammar-alternation-ends
                   (cdr entry) pos mode table memo))))
        (ends (regex-harness-grammar-start-ends name ends pos)))
     (mv ends (hons-acons key ends memo))))

 ; Whether what is at the place POS of a class is the start of a range
 ; by the side condition [SC14]: an item and a hyphen, with all the
 ; white space and the comments of the mode between them,
 ; and then a character that is neither "]" nor a hyphen
 ; (the function regex-harness-grammar-after-hyphen).

 (defun regex-harness-grammar-range-p (pos mode table memo)
   (b* (((mv ends memo)
         (regex-harness-grammar-rule-ends
          "class-item" pos mode table memo)))
     (regex-harness-grammar-range-after-p ends mode table memo)))

 (defun regex-harness-grammar-range-after-p (places mode table memo)
   (b* (((when (endp places)) (mv nil memo))
        ((mv ends memo)
         (regex-harness-grammar-rule-ends
          "ws" (car places) mode table memo))
        (hyphen (car (last ends)))
        ((unless (and (consp (cdr hyphen))
                      (equal (cadr hyphen) (char-code #\-))))
         (regex-harness-grammar-range-after-p
          (cdr places) mode table memo))
        (next (regex-harness-grammar-after-hyphen
               (regex-harness-grammar-next hyphen) mode table))
        ((unless (member next (list (char-code #\-) (char-code #\]))))
         (mv t memo)))
     (regex-harness-grammar-range-after-p (cdr places) mode table memo)))

 (defun regex-harness-grammar-alternation-ends (alternation
                                                pos mode table memo)
   (b* (((when (endp alternation)) (mv nil memo))
        ((mv ends1 memo)
         (regex-harness-grammar-concatenation-ends
          (car alternation) (list pos) mode table memo))
        ((mv ends2 memo)
         (regex-harness-grammar-alternation-ends
          (cdr alternation) pos mode table memo)))
     (mv (regex-harness-grammar-union ends1 ends2) memo)))

 (defun regex-harness-grammar-concatenation-ends (concatenation
                                                  places mode table memo)
   (b* (((when (or (endp concatenation)
                   (endp places)))
         (mv places memo))
        (range (abnf::repetition->range (car concatenation)))
        (max (abnf::repeat-range->max range))
        ((mv places memo)
         (regex-harness-grammar-repetition-ends
          (abnf::repetition->element (car concatenation))
          (abnf::repeat-range->min range)
          (and (eq (acl2::nati-kind max) :finite)
               (acl2::nati-finite->get max))
          places nil mode table memo)))
     (regex-harness-grammar-concatenation-ends
      (cdr concatenation) places mode table memo)))

 ; PLACES are the places after some number of the elements,
 ; MIN and MAX say how many more there must and can be
 ; (MAX is nil if there is no bound), and DONE are the ends so far.
 ; Once MIN is zero, a place that is in DONE is not tried again:
 ; it was tried when at least as many elements could still follow.

 (defun regex-harness-grammar-repetition-ends (element min max
                                                       places done
                                                       mode table memo)
   (b* ((done (if (zp min)
                  (regex-harness-grammar-union places done)
                done))
        ((when (or (endp places)
                   (and max (zp max))))
         (mv done memo))
        ((mv places memo)
         (regex-harness-grammar-element-ends-of-places
          element places mode table memo))
        (min (if (zp min) 0 (- min 1)))
        (places (if (zp min)
                    (regex-harness-grammar-difference places done)
                  places)))
     (regex-harness-grammar-repetition-ends
      element min (and max (- max 1)) places done mode table memo)))

 (defun regex-harness-grammar-element-ends-of-places (element
                                                      places mode table memo)
   (b* (((when (endp places)) (mv nil memo))
        ((mv ends1 memo)
         (regex-harness-grammar-element-ends
          element (car places) mode table memo))
        ((mv ends2 memo)
         (regex-harness-grammar-element-ends-of-places
          element (cdr places) mode table memo)))
     (mv (regex-harness-grammar-union ends1 ends2) memo)))

 (defun regex-harness-grammar-element-ends (element pos mode table memo)
   (case (abnf::element-kind element)
     (:rulename
      (regex-harness-grammar-rule-ends
       (abnf::rulename->get (abnf::element-rulename->get element))
       pos mode table memo))
     (:group
      (regex-harness-grammar-alternation-ends
       (abnf::element-group->get element) pos mode table memo))
     (:option
      (b* (((mv ends memo)
            (regex-harness-grammar-alternation-ends
             (abnf::element-option->get element) pos mode table memo)))
        (mv (regex-harness-grammar-union (list pos) ends) memo)))
     (:char-val
      (b* ((char-val (abnf::element-char-val->get element))
           (after (abnf::char-val-case
                   char-val
                   :sensitive (regex-harness-grammar-after-chars
                               (coerce char-val.get 'list) nil pos)
                   :insensitive (regex-harness-grammar-after-chars
                                 (coerce char-val.get 'list) t pos))))
        (mv (and after (list after)) memo)))
     (:num-val
      (b* ((num-val (abnf::element-num-val->get element))
           (after (abnf::num-val-case
                   num-val
                   :direct (regex-harness-grammar-after-nats num-val.get pos)
                   :range (and (consp (cdr pos))
                               (<= num-val.min (cadr pos))
                               (<= (cadr pos) num-val.max)
                               (regex-harness-grammar-next pos)))))
        (mv (and after (list after)) memo)))
     (t (prog2$ (er hard? 'regex-harness-grammar "Prose: ~x0." element)
                (mv nil memo))))))

; Whether all of NATS has a tree of the rule NAME, in the mode MODE.

(defun regex-harness-grammar-matches (name nats mode table)
  (b* (((mv ends memo)
        (regex-harness-grammar-rule-ends name (cons 0 nats) mode table nil))
       (- (fast-alist-free memo)))
    (and (consp ends)
         (atom (cdr (car (last ends)))))))

(defconst *regex-harness-grammar-table*
  (regex-harness-grammar-table *regex-grammar*))

; The scalar values of a string of ASCII characters.

(defun regex-harness-grammar-codes (string)
  (acl2::chars=>nats (coerce string 'list)))

(defun regex-harness-grammar-mode (nats)
  (cond ((not (member (char-code #\x) nats)) :off)
        ((and (equal (take 4 nats) (regex-harness-grammar-codes "(?x)"))
              (not (member (char-code #\x) (nthcdr 4 nats))))
         :on)
        (t :any)))

(defun regex-harness-grammar-accepts (nats mode)
  (regex-harness-grammar-matches "pattern" nats mode
                                 *regex-harness-grammar-table*))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The comparison.
;
; The kinds of the errors of the parser of the crate for a text
; that has a tree under the grammar but breaks one of the side conditions
; [SC5], [SC6], [SC7], [SC8], [SC9], [SC10], [SC15] and [SC16].

(defconst *regex-harness-grammar-kinds*
  '("ClassRangeInvalid"
    "ClassRangeLiteral"
    "DecimalInvalid"
    "EscapeHexInvalid"
    "FlagDuplicate"
    "GroupNameDuplicate"
    "GroupNameInvalid"
    "NestLimitExceeded"
    "RepetitionCountInvalid"
    "SpecialWordBoundaryUnrecognized"))

(defun regex-harness-grammar-count (index counts)
  (update-nth index (+ 1 (nth index counts)) counts))

(defun regex-harness-grammar-kind-count (kind kinds)
  (b* ((pair (assoc-equal kind kinds)))
    (put-assoc-equal kind (+ 1 (if pair (cdr pair) 0)) kinds)))

; COUNTS is a list of nine numbers: the texts of the modes :off,
; :on and :any; the texts that the parser of the crate accepts
; and that have a tree, and those that have none, which are errors
; of the grammar; the texts that the parser rejects and that have no tree;
; those that it rejects, that have a tree, and that are decided,
; with one of the kinds above, and with another kind,
; which are errors of the grammar; and those that it rejects,
; that have a tree, and that are not decided, because the mode is :any.
; KINDS has, for the seventh number, the texts of each kind.

(defun regex-harness-grammar-objects (objects counts kinds)
  (b* (((when (endp objects)) (mv counts kinds))
       (object (car objects))
       ((unless (and (true-listp object)
                     (equal (len object) 3)
                     (nat-listp (second object))
                     (or (eq (third object) :accepted)
                         (stringp (third object)))))
        (prog2$ (er hard? 'regex-harness-grammar-compare
                    "Malformed: ~x0." object)
                (mv counts kinds)))
       (number (first object))
       (nats (second object))
       (verdict (third object))
       (mode (regex-harness-grammar-mode nats))
       (counts (regex-harness-grammar-count (case mode
                                              (:off 0)
                                              (:on 1)
                                              (t 2))
                                            counts))
       (tree (regex-harness-grammar-accepts nats mode))
       ((when (eq verdict :accepted))
        (prog2$
         (and (not tree)
              (cw "~x0: accepted by the crate, no tree in the mode ~x1.~%"
                  number mode))
         (regex-harness-grammar-objects
          (cdr objects)
          (regex-harness-grammar-count (if tree 3 4) counts)
          kinds)))
       ((unless tree)
        (regex-harness-grammar-objects
         (cdr objects)
         (regex-harness-grammar-count 5 counts)
         kinds))
       ((when (eq mode :any))
        (regex-harness-grammar-objects
         (cdr objects)
         (regex-harness-grammar-count 8 counts)
         kinds))
       ((when (member-equal verdict *regex-harness-grammar-kinds*))
        (regex-harness-grammar-objects
         (cdr objects)
         (regex-harness-grammar-count 6 counts)
         (regex-harness-grammar-kind-count verdict kinds))))
    (prog2$
     (cw "~x0: a tree in the mode ~x1, rejected by the crate as ~s2.~%"
         number mode verdict)
     (regex-harness-grammar-objects
      (cdr objects)
      (regex-harness-grammar-count 7 counts)
      kinds))))

; Compare the texts of a file.  For example:
;   (regex-harness-grammar-compare "/data/regex-texts.lsp" state)
; It prints each text that is an error of the grammar, and the numbers.

(defun regex-harness-grammar-compare (filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'regex-harness-grammar-compare
                    "Cannot read ~x0." filename)
                state))
       ((mv counts kinds)
        (regex-harness-grammar-objects
         objects (make-list 9 :initial-element 0) nil))
       (- (cw "Texts: ~x0 with the flag x off, ~x1 with it on, ~
               and ~x2 others.~%~
               Accepted by the parser of the crate: ~
               ~x3 with a tree, ~x4 with none.~%~
               Rejected by the parser of the crate: ~x5 with no tree; ~
               ~x6 with a tree that breaks a side condition, ~
               ~x7 with a tree and another kind of error; ~
               ~x8 with a tree, not decided.~%~
               The kinds of the errors for the side conditions: ~x9.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
              (nth 4 counts) (nth 5 counts) (nth 6 counts) (nth 7 counts)
              (nth 8 counts) kinds)))
    state))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Random texts with a tree.
;
; The height of a rule is the least height of a tree of the rule,
; so that the choices can be bounded in depth:
; where the depth that is left is less than the height
; of every alternative, an alternative of the least height is taken,
; and a repetition has no more elements than it must.
; HEIGHTS is an alist from the names of the rules to their heights,
; without the rules whose height is not known yet.

(defun regex-harness-grammar-least (x y)
  (cond ((null x) y)
        ((null y) x)
        (t (min x y))))

(mutual-recursion

 (defun regex-harness-grammar-alternation-height (alternation heights)
   (if (endp alternation)
       nil
     (regex-harness-grammar-least
      (regex-harness-grammar-concatenation-height (car alternation) heights)
      (regex-harness-grammar-alternation-height (cdr alternation) heights))))

 (defun regex-harness-grammar-concatenation-height (concatenation heights)
   (b* (((when (endp concatenation)) 0)
        (range (abnf::repetition->range (car concatenation)))
        (first (if (equal (abnf::repeat-range->min range) 0)
                   0
                 (regex-harness-grammar-element-height
                  (abnf::repetition->element (car concatenation)) heights)))
        (rest (regex-harness-grammar-concatenation-height
               (cdr concatenation) heights)))
     (and first rest (max first rest))))

 (defun regex-harness-grammar-element-height (element heights)
   (case (abnf::element-kind element)
     (:rulename
      (cdr (assoc-equal
            (abnf::rulename->get (abnf::element-rulename->get element))
            heights)))
     (:group
      (regex-harness-grammar-alternation-height
       (abnf::element-group->get element) heights))
     (t 0))))

(defun regex-harness-grammar-heights-once (rules heights)
  (b* (((when (endp rules)) nil)
       (height (regex-harness-grammar-alternation-height
                (abnf::rule->definiens (car rules)) heights))
       (rest (regex-harness-grammar-heights-once (cdr rules) heights)))
    (if height
        (acons (abnf::rulename->get (abnf::rule->name (car rules)))
               (+ 1 height)
               rest)
      rest)))

(defun regex-harness-grammar-heights (rules heights)
  (b* ((next (regex-harness-grammar-heights-once rules heights)))
    (if (equal next heights)
        heights
      (regex-harness-grammar-heights rules next))))

(defconst *regex-harness-grammar-heights*
  (regex-harness-grammar-heights *regex-grammar* nil))

; The pseudorandom choices: RNG is the state of a linear congruential
; generator, of which the high bits are used.

(defun regex-harness-grammar-random (rng)
  (mod (+ (* rng 6364136223846793005) 1442695040888963407)
       (expt 2 64)))

(defun regex-harness-grammar-below (n rng)
  (mod (floor rng (expt 2 33)) n))

; The scalar values that are chosen seven times in eight
; where a rule has a range of them, if the range has some:
; the printing ASCII characters, controls, white space,
; the zero width space, which is not white space,
; a letter with a mark, a combining mark, a Greek letter,
; a noncharacter, an emoji, and the last scalar value.

(defun regex-harness-grammar-from-to (first last)
  (if (or (not (natp first)) (not (natp last)) (< last first))
      nil
    (cons first (regex-harness-grammar-from-to (+ 1 first) last))))

(defconst *regex-harness-grammar-scalars*
  (append (regex-harness-grammar-from-to 32 126)
          '(0 9 10 13 127 #x85 #xA0 #xE9 #x300 #x3B1 #x200B #x2028 #x3000
            #xFFFF #x1F600 #x10FFFF)))

(defun regex-harness-grammar-within (scalars min max)
  (cond ((endp scalars) nil)
        ((and (<= min (car scalars))
              (<= (car scalars) max))
         (cons (car scalars)
               (regex-harness-grammar-within (cdr scalars) min max)))
        (t (regex-harness-grammar-within (cdr scalars) min max))))

; A scalar value from MIN to MAX; not the letter x if it can be another,
; so that fewer texts have the mode :any.

(defun regex-harness-grammar-pick (min max rng)
  (b* ((scalars (regex-harness-grammar-within
                 *regex-harness-grammar-scalars* min max))
       (rng (regex-harness-grammar-random rng))
       (common (and scalars
                    (not (equal (regex-harness-grammar-below 8 rng) 0))))
       (rng (regex-harness-grammar-random rng))
       (value (if common
                  (nth (regex-harness-grammar-below (len scalars) rng)
                       scalars)
                (+ min (regex-harness-grammar-below (+ 1 (- max min)) rng))))
       (value (cond ((not (equal value (char-code #\x))) value)
                    ((< value max) (+ 1 value))
                    ((< min value) (- value 1))
                    (t value))))
    (mv value rng)))

; The alternatives whose height is not above DEPTH.

(defun regex-harness-grammar-shallow (alternation depth)
  (b* (((when (endp alternation)) nil)
       (height (regex-harness-grammar-concatenation-height
                (car alternation) *regex-harness-grammar-heights*))
       (rest (regex-harness-grammar-shallow (cdr alternation) depth)))
    (if (and height (<= height depth))
        (cons (car alternation) rest)
      rest)))

; An alternative of the least height.

(defun regex-harness-grammar-lowest (alternation)
  (b* (((when (endp (cdr alternation))) (car alternation))
       (rest (regex-harness-grammar-lowest (cdr alternation)))
       (height1 (regex-harness-grammar-concatenation-height
                 (car alternation) *regex-harness-grammar-heights*))
       (height2 (regex-harness-grammar-concatenation-height
                 rest *regex-harness-grammar-heights*)))
    (if (and height1
             (or (not height2) (<= height1 height2)))
        (car alternation)
      rest)))

; In the mode :off the rule ws gives nothing.  In the mode :on
; the rules that [SC2] is about give the letter a where they would give
; white space or "#", and a comment ends with a line feed.
; In both modes the rules ws and sp give nothing three times in four.
; The other side conditions are not looked at, so that a text
; may have no tree that meets them.

(mutual-recursion

 (defun regex-harness-grammar-rule-text (name depth mode rng)
   (b* ((entry (cdr (hons-get name (cdr *regex-harness-grammar-table*))))
        ((unless entry)
         (prog2$ (er hard? 'regex-harness-grammar "No rule ~x0." name)
                 (mv nil rng)))
        (rng (regex-harness-grammar-random rng))
        ((when (or (and (eq mode :off)
                        (equal name "ws"))
                   (and (member-equal name '("ws" "sp"))
                        (not (equal (regex-harness-grammar-below 4 rng) 0)))))
         (mv nil rng))
        ((mv nats rng)
         (regex-harness-grammar-alternation-text
          (cdr entry) (- depth 1) mode rng))
        ((when (and (eq mode :on)
                    (equal name "comment")))
         (mv (if (equal (car (last nats)) 10)
                 nats
               (append nats (list 10)))
             rng))
        ((when (and (eq mode :on)
                    (member-equal name *regex-harness-grammar-bare-rules*)
                    (or (equal nats (list (char-code #\#)))
                        (regex-harness-grammar-matches
                         "white-space" nats :any
                         *regex-harness-grammar-table*))))
         (mv (list (char-code #\a)) rng)))
     (mv nats rng)))

 (defun regex-harness-grammar-alternation-text (alternation depth mode rng)
   (b* ((shallow (regex-harness-grammar-shallow alternation depth))
        (rng (regex-harness-grammar-random rng))
        (concatenation
         (if shallow
             (nth (regex-harness-grammar-below (len shallow) rng) shallow)
           (regex-harness-grammar-lowest alternation))))
     (regex-harness-grammar-concatenation-text
      concatenation depth mode rng)))

 (defun regex-harness-grammar-concatenation-text (concatenation
                                                  depth mode rng)
   (b* (((when (endp concatenation)) (mv nil rng))
        (range (abnf::repetition->range (car concatenation)))
        (element (abnf::repetition->element (car concatenation)))
        (min (abnf::repeat-range->min range))
        (max (abnf::repeat-range->max range))
        (height (regex-harness-grammar-element-height
                 element *regex-harness-grammar-heights*))
        (more (cond ((< depth height) 0)
                    ((eq (acl2::nati-kind max) :finite)
                     (min 4 (- (acl2::nati-finite->get max) min)))
                    (t 4)))
        ((mv nats1 rng)
         (regex-harness-grammar-repetition-text
          element min more depth mode rng))
        ((mv nats2 rng)
         (regex-harness-grammar-concatenation-text
          (cdr concatenation) depth mode rng)))
     (mv (append nats1 nats2) rng)))

 ; MIN elements, and up to MORE others, each with two chances in five.

 (defun regex-harness-grammar-repetition-text (element
                                               min more depth mode rng)
   (b* ((rng (regex-harness-grammar-random rng))
        ((when (and (zp min)
                    (or (zp more)
                        (<= 2 (regex-harness-grammar-below 5 rng)))))
         (mv nil rng))
        ((mv nats1 rng)
         (regex-harness-grammar-element-text element depth mode rng))
        ((mv nats2 rng)
         (regex-harness-grammar-repetition-text
          element
          (if (zp min) 0 (- min 1))
          (if (zp min) (- more 1) more)
          depth mode rng)))
     (mv (append nats1 nats2) rng)))

 (defun regex-harness-grammar-element-text (element depth mode rng)
   (case (abnf::element-kind element)
     (:rulename
      (regex-harness-grammar-rule-text
       (abnf::rulename->get (abnf::element-rulename->get element))
       depth mode rng))
     (:group
      (regex-harness-grammar-alternation-text
       (abnf::element-group->get element) depth mode rng))
     (:option
      (b* ((alternation (abnf::element-option->get element))
           (rng (regex-harness-grammar-random rng))
           ((when (or (endp (regex-harness-grammar-shallow alternation
                                                           depth))
                      (equal (regex-harness-grammar-below 2 rng) 0)))
            (mv nil rng)))
        (regex-harness-grammar-alternation-text alternation depth mode rng)))
     (:char-val
      (b* ((char-val (abnf::element-char-val->get element)))
        (mv (abnf::char-val-case
             char-val
             :sensitive (regex-harness-grammar-codes char-val.get)
             :insensitive (regex-harness-grammar-codes char-val.get))
            rng)))
     (:num-val
      (b* ((num-val (abnf::element-num-val->get element)))
        (abnf::num-val-case
         num-val
         :direct (mv num-val.get rng)
         :range (b* (((mv value rng)
                      (regex-harness-grammar-pick
                       num-val.min num-val.max rng)))
                  (mv (list value) rng)))))
     (t (prog2$ (er hard? 'regex-harness-grammar "Prose: ~x0." element)
                (mv nil rng))))))

; A text is written as its scalar values in hexadecimal digits,
; with a space between two of them, on a line.

(defun regex-harness-grammar-line (nats)
  (cond ((endp nats) nil)
        ((endp (cdr nats)) (explode-nonnegative-integer (car nats) 16 nil))
        (t (append (explode-nonnegative-integer (car nats) 16 nil)
                   (cons #\Space
                         (regex-harness-grammar-line (cdr nats)))))))

; Every other text is for the flag x off, and the others
; start with (?x) and are for the flag x on.

(defun regex-harness-grammar-write (number count rng channel state)
  (declare (xargs :stobjs state))
  (b* (((when (<= count number)) state)
       (mode (if (evenp number) :off :on))
       (rng (regex-harness-grammar-random rng))
       (depth (+ 9 (regex-harness-grammar-below 8 rng)))
       ((mv nats rng)
        (regex-harness-grammar-rule-text "pattern" depth mode rng))
       (nats (if (eq mode :on)
                 (append (regex-harness-grammar-codes "(?x)") nats)
               nats))
       (state (princ$ (coerce (regex-harness-grammar-line nats) 'string)
                      channel state))
       (state (newline channel state)))
    (regex-harness-grammar-write (+ 1 number) count rng channel state)))

; Write COUNT random texts that have a tree.  For example:
;   (regex-harness-grammar-sentences 1 10000 "/data/sentences.txt" state)
; The first argument starts the pseudorandom choices.

(defun regex-harness-grammar-sentences (seed count filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state)
        (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (er hard? 'regex-harness-grammar-sentences
                    "Cannot write ~x0." filename)
                state))
       (state (regex-harness-grammar-write
               0 count (+ 1 (* 2 (nfix seed))) channel state)))
    (close-output-channel channel state)))
