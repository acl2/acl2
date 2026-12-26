; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "compare-regex-orders")
(include-book "../regular-expression-match-iterations")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the list of the matches
; that an engine finds one after the other
; for a regular expression in a text
; with the list of each named iteration of this library in each named order
; (the function regular-expression-all-matches),
; for the regular expressions and the texts of a file
; and the results of one or more engines.
; The script generate.py of the directory regex-orders writes the file,
; and a program all-matches of that directory,
; or the program regex-all-matches of the directory rust-regex,
; writes the results of an engine:
; see the section "Validation" of ../README.md.
;
; The file is the one that the book compare-regex-orders reads,
; and the regular expression of a tree is the one of that book.
; A file of results has one object for each regular expression,
; in the same order, of the form
;
;   (number result ... result)
;
; with one result for each text: the list of the matches,
; each as (start end), which is nil if there is none.
; It is (number :rejected) if the engine did not accept the pattern.

(program)

; The nine ways: each order with each iteration.

(defconst *compare-regex-iterations-ways*
  (list (cons (match-order-passing) (match-iteration-retrying))
        (cons (match-order-passing) (match-iteration-advancing))
        (cons (match-order-passing) (match-iteration-skipping))
        (cons (match-order-ending) (match-iteration-retrying))
        (cons (match-order-ending) (match-iteration-advancing))
        (cons (match-order-ending) (match-iteration-skipping))
        (cons (match-order-rejecting) (match-iteration-retrying))
        (cons (match-order-rejecting) (match-iteration-advancing))
        (cons (match-order-rejecting) (match-iteration-skipping))))

; The matches of a regular expression in a text, in an order
; and an iteration, in the form of a result.

(defun compare-regex-iterations-shown (matches)
  (if (endp matches)
      nil
    (cons (list (match-stretch->start (car matches))
                (match-stretch->end (car matches)))
          (compare-regex-iterations-shown (cdr matches)))))

; The results of the nine ways for a text.

(defun compare-regex-iterations-nine (ways regex text ver)
  (if (endp ways)
      nil
    (cons (compare-regex-iterations-shown
           (regular-expression-all-matches (cdr (car ways))
                                           (car (car ways))
                                           regex
                                           text
                                           ver))
          (compare-regex-iterations-nine (cdr ways) regex text ver))))

(defun compare-regex-iterations-texts (regex texts ver)
  (if (endp texts)
      nil
    (cons (compare-regex-iterations-nine *compare-regex-iterations-ways*
                                         regex
                                         (car texts)
                                         ver)
          (compare-regex-iterations-texts regex (cdr texts) ver))))

; For each object of the file, the list of those lists of nine,
; after whether no quantifier of the pattern is on a part
; that can match an empty stretch, as far as the form of the part says
; (the function regular-expression-repeated-parts-nonempty-p).
; For such a regular expression the three orders are the same, by a theorem,
; so the differences are those of the iterations.

(defun compare-regex-iterations-ours (objects ver)
  (b* (((when (endp objects)) nil)
       (object (car objects))
       (regex (compare-regex-orders-regex (second object)))
       (texts (cddr object))
       ((unless (and (regular-expression-p regex)
                     (code-point-list-listp texts)))
        (er hard? 'compare-regex-iterations "Malformed: ~x0." object)))
    (cons (cons (regular-expression-repeated-parts-nonempty-p regex)
                (compare-regex-iterations-texts regex texts ver))
          (compare-regex-iterations-ours (cdr objects) ver))))

; Add 1 to each of the nine counts whose way gives the result of the engine.

(defun compare-regex-iterations-count (nine theirs counts)
  (if (endp nine)
      nil
    (cons (if (equal (car nine) theirs)
              (+ 1 (car counts))
            (car counts))
          (compare-regex-iterations-count (cdr nine) theirs (cdr counts)))))

; Compare the results of an engine for the texts of one regular expression.
; Print the texts on which the result is not that of the way
; of the index SHOW, while fewer than ten have been printed.

(defun compare-regex-iterations-one (object texts nines results show
                                            counts shown)
  (b* (((when (endp texts)) (mv counts shown))
       (theirs (car results))
       (nine (car nines))
       (ours (nth show nine))
       (print (and (not (equal ours theirs))
                   (< shown 10)))
       (- (and print
               (cw "~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   (first object) (second object) (car texts) ours
                   theirs))))
    (compare-regex-iterations-one object
                                  (cdr texts)
                                  (cdr nines)
                                  (cdr results)
                                  show
                                  (compare-regex-iterations-count nine
                                                                  theirs
                                                                  counts)
                                  (if print (+ 1 shown) shown))))

; The numbers are counted apart for the regular expressions
; with no quantifier on a part that can match an empty stretch (PLAIN)
; and for the others (OTHER): for each, the list of the nine counts
; after the number of the regular expressions and the number of the texts.
; REJECTED is the number of the regular expressions
; that the engine did not accept.

(defun compare-regex-iterations-objects (objects ours results show plain
                                                 other rejected shown)
  (b* (((when (endp objects)) (mv plain other rejected))
       (object (car objects))
       (result (car results))
       (texts (cddr object))
       ((unless (and (consp result)
                     (equal (first result) (first object))))
        (prog2$ (er hard? 'compare-regex-iterations
                    "The results do not have the number ~x0."
                    (first object))
                (mv plain other rejected)))
       ((when (equal (cdr result) '(:rejected)))
        (compare-regex-iterations-objects (cdr objects)
                                          (cdr ours)
                                          (cdr results)
                                          show
                                          plain
                                          other
                                          (+ 1 rejected)
                                          shown))
       ((unless (equal (len texts) (len (cdr result))))
        (prog2$ (er hard? 'compare-regex-iterations "Malformed: ~x0."
                    result)
                (mv plain other rejected)))
       (plain-p (car (car ours)))
       (numbers (if plain-p plain other))
       ((mv counts shown)
        (compare-regex-iterations-one object texts (cdr (car ours))
                                      (cdr result) show (cddr numbers)
                                      shown))
       (numbers (list* (+ 1 (first numbers))
                       (+ (len texts) (second numbers))
                       counts)))
    (compare-regex-iterations-objects (cdr objects)
                                      (cdr ours)
                                      (cdr results)
                                      show
                                      (if plain-p numbers plain)
                                      (if plain-p other numbers)
                                      rejected
                                      shown)))

; Print the three counts of an order, from an offset of the counts.

(defun compare-regex-iterations-print (label counts offset)
  (cw "  ~s0: :retrying on ~x1, :advancing on ~x2, :skipping on ~x3.~%"
      label
      (nth offset counts)
      (nth (+ 1 offset) counts)
      (nth (+ 2 offset) counts)))

(defun compare-regex-iterations-files (filenames objects ours show state)
  (declare (xargs :stobjs state))
  (b* (((when (endp filenames)) state)
       ((mv results state)
        (acl2::read-file-objects (car filenames) state))
       ((unless (and (consp results)
                     (equal (len results) (len objects))))
        (prog2$ (er hard? 'compare-regex-iterations
                    "Cannot read ~x0, or it has another length."
                    (car filenames))
                state))
       (- (cw "~%~s0:~%" (car filenames)))
       ((mv plain other rejected)
        (compare-regex-iterations-objects objects ours results show
                                          '(0 0 0 0 0 0 0 0 0 0 0)
                                          '(0 0 0 0 0 0 0 0 0 0 0)
                                          0
                                          0))
       (- (cw "No quantifier on a part that can match an empty stretch: ~
               ~x0 regular expressions, ~x1 texts.~%~
               The list of the matches is that of~%"
              (first plain) (second plain)))
       (- (compare-regex-iterations-print "each order" plain 2))
       (- (cw "The others: ~x0 regular expressions, ~x1 texts.~%~
               The list of the matches is that of~%"
              (first other) (second other)))
       (- (compare-regex-iterations-print "the :passing order" other 2))
       (- (compare-regex-iterations-print "the :ending order" other 5))
       (- (compare-regex-iterations-print "the :rejecting order" other 8))
       (- (cw "Rejected by the engine: ~x0.~%" rejected)))
    (compare-regex-iterations-files (cdr filenames) objects ours show
                                    state)))

; The index of a way.

(defun compare-regex-iterations-index (order iteration)
  (+ (* 3 (match-order-case order :passing 0 :ending 1 :rejecting 2))
     (match-iteration-case iteration
                           :retrying 0
                           :advancing 1
                           :skipping 2)))

; Compare the regular expressions of a file
; with the results of the engines, one file for each engine.  For example:
;   (compare-regex-iterations (match-order-ending)
;                             (match-iteration-retrying)
;                             (version-v16.0.0)
;                             "/tmp/trees.lsp"
;                             '("/tmp/results-1.lsp" "/tmp/results-2.lsp")
;                             state)
; For each engine it prints the first ten texts on which its result
; is not that of the order and the iteration given,
; and the numbers of the texts on which its result is that
; of each order with each iteration: first for the regular expressions
; in which no quantifier is on a part that can match an empty stretch,
; for which the three orders are the same, and then for the others.

(defun compare-regex-iterations (order iteration ver trees-filename
                                       results-filenames state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects trees-filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'compare-regex-iterations "Cannot read ~x0."
                    trees-filename)
                state))
       (ours (compare-regex-iterations-ours objects ver)))
    (compare-regex-iterations-files results-filenames
                                    objects
                                    ours
                                    (compare-regex-iterations-index
                                     order iteration)
                                    state)))
