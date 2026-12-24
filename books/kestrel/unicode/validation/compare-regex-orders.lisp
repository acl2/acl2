; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "compare-regex-matches")
(include-book "../regular-expression-match-orders")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the first match
; that an engine finds for a regular expression in a text
; with the first match of each named order of this library
; (the function regular-expression-ordered-search),
; for the regular expressions and the texts of a file
; and the results of one or more engines.
; The script generate.py of the directory regex-orders writes the file,
; and a program of that directory, or the program regex-first-matches
; of the directory rust-regex, writes the results of an engine:
; see the section "Validation" of ../README.md.
;
; The file has one object for each regular expression, of the form
;
;   (number tree text ... text)
;
; where the tree is in the form that the book compare-regex-matches reads,
; and each text is a list of code points.
; A file of results has one object for each regular expression,
; in the same order, of the form
;
;   (number result ... result)
;
; with one result for each text: nil, for no match, or (start end),
; the positions of the first match.
; It is (number :rejected) if the engine did not accept the pattern.

(program)

; The regular expression of a tree.
; Each quantifier of the pattern (*, +, ?, a repetition with numbers,
; and the lazy form of each) becomes a repetition with numbers,
; which the :passing order and the :ending order take
; as the regular expression that it stands for,
; and for which the :rejecting order has a rule of its own.
; The other forms are as in the book compare-regex-matches.

(defun compare-regex-orders-regex (tree)
  (case (car tree)
    (:cat (regular-expression-concat
           (compare-regex-orders-regex (second tree))
           (compare-regex-orders-regex (third tree))))
    (:alt (regular-expression-alt
           (compare-regex-orders-regex (second tree))
           (compare-regex-orders-regex (third tree))))
    (:star (regular-expression-repeat
            (compare-regex-orders-regex (second tree)) 0 nil t))
    (:lstar (regular-expression-repeat
             (compare-regex-orders-regex (second tree)) 0 nil nil))
    (:plus (regular-expression-repeat
            (compare-regex-orders-regex (second tree)) 1 nil t))
    (:lplus (regular-expression-repeat
             (compare-regex-orders-regex (second tree)) 1 nil nil))
    (:opt (regular-expression-repeat
           (compare-regex-orders-regex (second tree)) 0 1 t))
    (:lopt (regular-expression-repeat
            (compare-regex-orders-regex (second tree)) 0 1 nil))
    (:rep (regular-expression-repeat
           (compare-regex-orders-regex (second tree))
           (third tree)
           (fourth tree)
           (and (fifth tree) t)))
    (t (compare-regex-matches-regex tree))))

; The first match of a regular expression in a text in an order,
; in the form of a result.

(defun compare-regex-orders-result (order regex text ver)
  (mv-let (found start end)
      (regular-expression-ordered-search order regex text ver)
    (and found (list start end))))

; For each text, the list of the results of the :passing order,
; of the :ending order and of the :rejecting order.

(defun compare-regex-orders-triples (regex texts ver)
  (if (endp texts)
      nil
    (cons (list (compare-regex-orders-result (match-order-passing)
                                             regex (car texts) ver)
                (compare-regex-orders-result (match-order-ending)
                                             regex (car texts) ver)
                (compare-regex-orders-result (match-order-rejecting)
                                             regex (car texts) ver))
          (compare-regex-orders-triples regex (cdr texts) ver))))

; Whether no quantifier of the pattern of a tree is on a part
; that can match an empty stretch, as far as the form of the part says
; (the function regular-expression-nullable-p).

(defun compare-regex-orders-quantifiers-nonempty (tree)
  (case (car tree)
    ((:cat :alt)
     (and (compare-regex-orders-quantifiers-nonempty (second tree))
          (compare-regex-orders-quantifiers-nonempty (third tree))))
    ((:star :plus :opt :lstar :lplus :lopt :rep)
     (and (not (regular-expression-nullable-p
                (compare-regex-orders-regex (second tree))))
          (compare-regex-orders-quantifiers-nonempty (second tree))))
    (t t)))

; The regular expressions are of three kinds:
;   0  no quantifier of the pattern is on a part
;      that can match an empty stretch;
;   1  a quantifier is, and no X+ of the regular expression
;      that the :passing order and the :ending order take
;      repeats such a part
;      (the function regular-expression-repetitions-nonempty-p),
;      because for them X? is a choice
;      and a repetition with numbers is made of copies;
;   2  the others.
; The :passing order and the :ending order are the same
; for the kinds 0 and 1, by a theorem.

(defun compare-regex-orders-kind (tree regex)
  (cond ((compare-regex-orders-quantifiers-nonempty tree) 0)
        ((regular-expression-repetitions-nonempty-p regex) 1)
        (t 2)))

; For each object of the file, a list of those triples after the kind.

(defun compare-regex-orders-ours (objects ver)
  (b* (((when (endp objects)) nil)
       (object (car objects))
       (regex (compare-regex-orders-regex (second object)))
       (texts (cddr object))
       ((unless (and (regular-expression-p regex)
                     (code-point-list-listp texts)))
        (er hard? 'compare-regex-orders "Malformed: ~x0." object)))
    (cons (cons (compare-regex-orders-kind (second object) regex)
                (compare-regex-orders-triples regex texts ver))
          (compare-regex-orders-ours (cdr objects) ver))))

; The texts on which two of the orders differ:
; the first and the second, the first and the third,
; and the second and the third.

(defun compare-regex-orders-differing-triples (triples n12 n13 n23)
  (if (endp triples)
      (mv n12 n13 n23)
    (b* ((triple (car triples)))
      (compare-regex-orders-differing-triples
       (cdr triples)
       (if (equal (first triple) (second triple)) n12 (+ 1 n12))
       (if (equal (first triple) (third triple)) n13 (+ 1 n13))
       (if (equal (second triple) (third triple)) n23 (+ 1 n23))))))

(defun compare-regex-orders-differing (ours n12 n13 n23)
  (if (endp ours)
      (mv n12 n13 n23)
    (mv-let (n12 n13 n23)
        (compare-regex-orders-differing-triples (cdr (car ours))
                                                n12 n13 n23)
      (compare-regex-orders-differing (cdr ours) n12 n13 n23))))

; Compare the results of an engine for the texts of one regular expression.
; Return three numbers: the texts on which the result of the engine
; is that of the :passing order, that of the :ending order,
; and that of the :rejecting order.
; Print the texts on which the result is not that of the order SHOW,
; while fewer than ten have been printed.

(defun compare-regex-orders-texts (object texts triples results show shown)
  (b* (((when (endp texts)) (mv 0 0 0 shown))
       (theirs (car results))
       (triple (car triples))
       (ours (match-order-case show
                               :passing (first triple)
                               :ending (second triple)
                               :rejecting (third triple)))
       (print (and (not (equal ours theirs))
                   (< shown 10)))
       (- (and print
               (cw "~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   (first object) (second object) (car texts) ours
                   theirs)))
       ((mv n1 n2 n3 shown)
        (compare-regex-orders-texts object (cdr texts) (cdr triples)
                                    (cdr results) show
                                    (if print (+ 1 shown) shown))))
    (mv (+ (if (equal (first triple) theirs) 1 0) n1)
        (+ (if (equal (second triple) theirs) 1 0) n2)
        (+ (if (equal (third triple) theirs) 1 0) n3)
        shown)))

; The numbers are counted apart for the three kinds.
; COUNTS is a list of sixteen numbers: for each kind in turn,
; the regular expressions, the texts, and the texts on which
; the result is that of the :passing order, that of the :ending order,
; and that of the :rejecting order;
; and then the regular expressions that the engine rejected.

(defun compare-regex-orders-add (counts offset numbers)
  (if (endp numbers)
      counts
    (compare-regex-orders-add
     (update-nth offset (+ (car numbers) (nth offset counts)) counts)
     (+ 1 offset)
     (cdr numbers))))

(defun compare-regex-orders-objects (objects ours results show counts shown)
  (b* (((when (endp objects)) counts)
       (object (car objects))
       (result (car results))
       (texts (cddr object))
       ((unless (and (consp result)
                     (equal (first result) (first object))))
        (er hard? 'compare-regex-orders
            "The results do not have the number ~x0." (first object)))
       ((when (equal (cdr result) '(:rejected)))
        (compare-regex-orders-objects (cdr objects) (cdr ours)
                                      (cdr results) show
                                      (compare-regex-orders-add counts 15
                                                                '(1))
                                      shown))
       ((unless (equal (len texts) (len (cdr result))))
        (er hard? 'compare-regex-orders "Malformed: ~x0." result))
       ((mv n1 n2 n3 shown)
        (compare-regex-orders-texts object texts (cdr (car ours))
                                    (cdr result) show shown))
       (counts (compare-regex-orders-add counts
                                         (* 5 (car (car ours)))
                                         (list 1 (len texts) n1 n2 n3))))
    (compare-regex-orders-objects (cdr objects) (cdr ours) (cdr results)
                                  show counts shown)))

; Print the five numbers of a kind, from an offset of the counts.

(defun compare-regex-orders-print (label counts offset)
  (cw "~s0: ~x1 regular expressions, ~x2 texts; ~
       the first match is that of the :passing order on ~x3, ~
       that of the :ending order on ~x4 ~
       and that of the :rejecting order on ~x5.~%"
      label
      (nth offset counts)
      (nth (+ 1 offset) counts)
      (nth (+ 2 offset) counts)
      (nth (+ 3 offset) counts)
      (nth (+ 4 offset) counts)))

(defun compare-regex-orders-files (filenames objects ours show state)
  (declare (xargs :stobjs state))
  (b* (((when (endp filenames)) state)
       ((mv results state)
        (acl2::read-file-objects (car filenames) state))
       ((unless (and (consp results)
                     (equal (len results) (len objects))))
        (prog2$ (er hard? 'compare-regex-orders
                    "Cannot read ~x0, or it has another length."
                    (car filenames))
                state))
       (- (cw "~%~s0:~%" (car filenames)))
       (counts (compare-regex-orders-objects
                objects ours results show
                '(0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 0))
       (- (compare-regex-orders-print
           "No quantifier on a part that can match an empty stretch"
           counts 0))
       (- (compare-regex-orders-print
           "Such a quantifier, and no X+ on such a part"
           counts 5))
       (- (compare-regex-orders-print "The others" counts 10))
       (- (cw "Rejected by the engine: ~x0.~%" (nth 15 counts))))
    (compare-regex-orders-files (cdr filenames) objects ours show state)))

; Compare the regular expressions of a file
; with the results of the engines, one file for each engine.  For example:
;   (compare-regex-orders (match-order-ending) (version-v16.0.0)
;                         "/tmp/trees.lsp"
;                         '("/tmp/results-1.lsp" "/tmp/results-2.lsp")
;                         state)
; It prints the numbers of the texts on which two of the orders differ,
; and for each engine the first ten texts on which its result
; is not that of the order SHOW, and the numbers for the three orders.

(defun compare-regex-orders (show ver trees-filename results-filenames
                                  state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects trees-filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'compare-regex-orders "Cannot read ~x0."
                    trees-filename)
                state))
       (ours (compare-regex-orders-ours objects ver))
       ((mv n12 n13 n23) (compare-regex-orders-differing ours 0 0 0))
       (- (cw "The first matches differ on ~x0 texts ~
               for the :passing order and the :ending order, ~
               on ~x1 for the :passing order and the :rejecting order, ~
               and on ~x2 for the :ending order ~
               and the :rejecting order.~%"
              n12 n13 n23)))
    (compare-regex-orders-files results-filenames objects ours show
                                state)))
