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

; The first match of a regular expression in a text in an order,
; in the form of a result.

(defun compare-regex-orders-result (order regex text ver)
  (mv-let (found start end)
      (regular-expression-ordered-search order regex text ver)
    (and found (list start end))))

; For each text, the pair of the result of the :passing order
; and of the result of the :ending order.

(defun compare-regex-orders-pairs (regex texts ver)
  (if (endp texts)
      nil
    (cons (cons (compare-regex-orders-result (match-order-passing)
                                             regex (car texts) ver)
                (compare-regex-orders-result (match-order-ending)
                                             regex (car texts) ver))
          (compare-regex-orders-pairs regex (cdr texts) ver))))

; Whether no quantifier of the pattern of a tree is on a part
; that can match an empty stretch, as far as the form of the part says
; (the function regular-expression-nullable-p).
; The quantifiers are *, +, ?, the repetitions with numbers,
; and the lazy form of each.

(defun compare-regex-orders-quantifiers-nonempty (tree)
  (case (car tree)
    ((:cat :alt)
     (and (compare-regex-orders-quantifiers-nonempty (second tree))
          (compare-regex-orders-quantifiers-nonempty (third tree))))
    ((:star :plus :opt :lstar :lplus :lopt :rep)
     (and (not (regular-expression-nullable-p
                (compare-regex-matches-regex (second tree))))
          (compare-regex-orders-quantifiers-nonempty (second tree))))
    (:group (compare-regex-orders-quantifiers-nonempty (third tree)))
    (:ci (compare-regex-orders-quantifiers-nonempty (second tree)))
    (t t)))

; The regular expressions are of three kinds:
;   0  no quantifier of the pattern is on a part
;      that can match an empty stretch;
;   1  a quantifier is, and no repetition of the regular expression
;      of the library repeats such a part
;      (the function regular-expression-repetitions-nonempty-p),
;      because the library makes X? a choice
;      and a repetition with numbers copies;
;   2  the others.
; The two orders are the same for the kinds 0 and 1, by a theorem.

(defun compare-regex-orders-kind (tree regex)
  (cond ((compare-regex-orders-quantifiers-nonempty tree) 0)
        ((regular-expression-repetitions-nonempty-p regex) 1)
        (t 2)))

; For each object of the file, a list of those pairs after the kind.

(defun compare-regex-orders-ours (objects ver)
  (b* (((when (endp objects)) nil)
       (object (car objects))
       (regex (compare-regex-matches-regex (second object)))
       (texts (cddr object))
       ((unless (and (regular-expression-p regex)
                     (code-point-list-listp texts)))
        (er hard? 'compare-regex-orders "Malformed: ~x0." object)))
    (cons (cons (compare-regex-orders-kind (second object) regex)
                (compare-regex-orders-pairs regex texts ver))
          (compare-regex-orders-ours (cdr objects) ver))))

; The texts on which the two orders differ.

(defun compare-regex-orders-differing-pairs (pairs)
  (if (endp pairs)
      0
    (+ (if (equal (car (car pairs)) (cdr (car pairs))) 0 1)
       (compare-regex-orders-differing-pairs (cdr pairs)))))

(defun compare-regex-orders-differing (ours)
  (if (endp ours)
      0
    (+ (compare-regex-orders-differing-pairs (cdr (car ours)))
       (compare-regex-orders-differing (cdr ours)))))

; Compare the results of an engine for the texts of one regular expression.
; Return two numbers: the texts on which the result of the engine
; is that of the :passing order, and those on which it is that
; of the :ending order.
; Print the texts on which the result is not that of the order SHOW,
; while fewer than ten have been printed.

(defun compare-regex-orders-texts (object texts pairs results show shown)
  (b* (((when (endp texts)) (mv 0 0 shown))
       (theirs (car results))
       (passing (car (car pairs)))
       (ending (cdr (car pairs)))
       (ours (match-order-case show :passing passing :ending ending))
       (print (and (not (equal ours theirs))
                   (< shown 10)))
       (- (and print
               (cw "~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   (first object) (second object) (car texts) ours
                   theirs)))
       ((mv n m shown)
        (compare-regex-orders-texts object (cdr texts) (cdr pairs)
                                    (cdr results) show
                                    (if print (+ 1 shown) shown))))
    (mv (+ (if (equal passing theirs) 1 0) n)
        (+ (if (equal ending theirs) 1 0) m)
        shown)))

; The numbers are counted apart for the three kinds.
; COUNTS is a list of thirteen numbers: for each kind in turn,
; the regular expressions, the texts, the texts on which
; the result is that of the :passing order, and those on which it is
; that of the :ending order;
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
                                      (compare-regex-orders-add counts 12
                                                                '(1))
                                      shown))
       ((unless (equal (len texts) (len (cdr result))))
        (er hard? 'compare-regex-orders "Malformed: ~x0." result))
       ((mv n m shown)
        (compare-regex-orders-texts object texts (cdr (car ours))
                                    (cdr result) show shown))
       (counts (compare-regex-orders-add counts
                                         (* 4 (car (car ours)))
                                         (list 1 (len texts) n m))))
    (compare-regex-orders-objects (cdr objects) (cdr ours) (cdr results)
                                  show counts shown)))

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
                '(0 0 0 0 0 0 0 0 0 0 0 0 0) 0))
       (- (cw "No quantifier on a part that can match an empty stretch: ~
               ~x0 regular expressions, ~x1 texts; ~
               the first match is that of the :passing order on ~x2 ~
               and that of the :ending order on ~x3.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts)
              (nth 3 counts)))
       (- (cw "Such a quantifier, and no such repetition ~
               in the library: ~
               ~x0 regular expressions, ~x1 texts; ~
               the first match is that of the :passing order on ~x2 ~
               and that of the :ending order on ~x3.~%"
              (nth 4 counts) (nth 5 counts) (nth 6 counts)
              (nth 7 counts)))
       (- (cw "The others: ~
               ~x0 regular expressions, ~x1 texts; ~
               the first match is that of the :passing order on ~x2 ~
               and that of the :ending order on ~x3.~%~
               Rejected by the engine: ~x4.~%"
              (nth 8 counts) (nth 9 counts) (nth 10 counts)
              (nth 11 counts) (nth 12 counts))))
    (compare-regex-orders-files (cdr filenames) objects ours show state)))

; Compare the regular expressions of a file
; with the results of the engines, one file for each engine.  For example:
;   (compare-regex-orders (match-order-ending) (version-v16.0.0)
;                         "/tmp/trees.lsp"
;                         '("/tmp/results-1.lsp" "/tmp/results-2.lsp")
;                         state)
; It prints the number of the texts on which the two orders differ,
; and for each engine the first ten texts on which its result
; is not that of the order SHOW, and the numbers for the two orders.

(defun compare-regex-orders (show ver trees-filename results-filenames
                                  state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects trees-filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'compare-regex-orders "Cannot read ~x0."
                    trees-filename)
                state))
       (ours (compare-regex-orders-ours objects ver))
       (- (cw "The :passing order and the :ending order differ ~
               on ~x0 texts.~%"
              (compare-regex-orders-differing ours))))
    (compare-regex-orders-files results-filenames objects ours show
                                state)))
