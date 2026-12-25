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
(include-book "../regular-expression-ordered-captures")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the first match
; that an engine finds for a regular expression in a text,
; with the stretches of its capturing groups,
; with the first match and the captures of a named order of this library
; (the function regular-expression-ordered-search-captures),
; for the regular expressions and the texts of a file
; and the results of one or more engines.
; The script generate.py of the directory regex-orders writes the file,
; with capturing groups when it is given the word groups,
; and four programs of that directory write the results of an engine
; with the stretches of the groups: first-matches.js, first-matches.pl,
; first-matches.php and first-matches.py.
; See the section "Validation" of ../README.md.
;
; The file has one object for each regular expression, of the form
;
;   (number tree text ... text)
;
; where the tree is in the form that the book compare-regex-matches reads,
; with (:group n r) for the capturing group with the number n,
; and each text is a list of code points.
; A file of results has one object for each regular expression,
; in the same order, of the form
;
;   (number result ... result)
;
; with one result for each text: nil, for no match,
; or (start end group ... group), the positions of the first match
; and then, for each group in the order of the numbers,
; (start end) for the stretch that the group has, or nil if it has none.
; It is (number :rejected) if the engine did not accept the pattern.

(program)

; The regular expression of a tree: as in the book compare-regex-orders,
; where each quantifier of the pattern is a repetition with numbers,
; and with the groups.

(defun compare-regex-captures-regex (tree)
  (case (car tree)
    (:group (regular-expression-group
             (second tree)
             (compare-regex-captures-regex (third tree))))
    (:cat (regular-expression-concat
           (compare-regex-captures-regex (second tree))
           (compare-regex-captures-regex (third tree))))
    (:alt (regular-expression-alt
           (compare-regex-captures-regex (second tree))
           (compare-regex-captures-regex (third tree))))
    (:star (regular-expression-repeat
            (compare-regex-captures-regex (second tree)) 0 nil t))
    (:lstar (regular-expression-repeat
             (compare-regex-captures-regex (second tree)) 0 nil nil))
    (:plus (regular-expression-repeat
            (compare-regex-captures-regex (second tree)) 1 nil t))
    (:lplus (regular-expression-repeat
             (compare-regex-captures-regex (second tree)) 1 nil nil))
    (:opt (regular-expression-repeat
           (compare-regex-captures-regex (second tree)) 0 1 t))
    (:lopt (regular-expression-repeat
            (compare-regex-captures-regex (second tree)) 0 1 nil))
    (:rep (regular-expression-repeat
           (compare-regex-captures-regex (second tree))
           (third tree)
           (fourth tree)
           (and (fifth tree) t)))
    (t (compare-regex-matches-regex tree))))

; The greatest number of a group of a regular expression, or 0.

(defun compare-regex-captures-greatest (indices)
  (if (endp indices)
      0
    (max (car indices) (compare-regex-captures-greatest (cdr indices)))))

; The items of the groups from the number K to the number N,
; from a list of captures.

(defun compare-regex-captures-groups (captures k n)
  (declare (xargs :measure (nfix (- (+ 1 n) k))))
  (if (or (not (natp k))
          (not (natp n))
          (< n k))
      nil
    (cons (b* ((capture? (group-capture-with-index k captures)))
            (and capture?
                 (list (group-capture->start capture?)
                       (group-capture->end capture?))))
          (compare-regex-captures-groups captures (+ 1 k) n))))

; The first match of a regular expression in a text in an order,
; with the stretches of the groups, in the form of a result.

(defun compare-regex-captures-result (order regex groups text ver)
  (mv-let (found start end captures)
      (regular-expression-ordered-search-captures order regex text ver)
    (and found
         (list* start
                end
                (compare-regex-captures-groups captures 1 groups)))))

; Compare the results of an engine for the texts of one regular expression.
; Return three numbers: the texts on which the result of the engine
; is that of the order; those on which the match is the same
; and the stretches of the groups are not; and the other texts.
; Print the texts of the last two kinds,
; while fewer than MOST of each have been printed.

(defun compare-regex-captures-texts (object regex groups texts results order
                                            ver most shown1 shown2)
  (b* (((when (endp texts)) (mv 0 0 0 shown1 shown2))
       (theirs (car results))
       (ours (compare-regex-captures-result order regex groups (car texts)
                                            ver))
       (same (equal ours theirs))
       (same-match (and (consp ours)
                        (consp theirs)
                        (equal (first ours) (first theirs))
                        (equal (second ours) (second theirs))))
       (print1 (and (not same) same-match (< shown1 most)))
       (print2 (and (not same) (not same-match) (< shown2 most)))
       (- (and print1
               (cw "Captures: ~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   (first object) (second object) (car texts) ours
                   theirs)))
       (- (and print2
               (cw "Match: ~x0: ~x1~%  on ~x2: ~x3 here, ~x4 there.~%"
                   (first object) (second object) (car texts) ours
                   theirs)))
       ((mv n1 n2 n3 shown1 shown2)
        (compare-regex-captures-texts object regex groups (cdr texts)
                                      (cdr results) order ver most
                                      (if print1 (+ 1 shown1) shown1)
                                      (if print2 (+ 1 shown2) shown2))))
    (mv (+ (if same 1 0) n1)
        (+ (if (and (not same) same-match) 1 0) n2)
        (+ (if (or same same-match) 0 1) n3)
        shown1
        shown2)))

; COUNTS is a list of six numbers: the regular expressions,
; the texts, the three numbers above,
; and the regular expressions that the engine rejected.

(defun compare-regex-captures-objects (objects results order ver most
                                               counts shown1 shown2)
  (b* (((when (endp objects)) counts)
       (object (car objects))
       (result (car results))
       (texts (cddr object))
       ((unless (and (consp result)
                     (equal (first result) (first object))))
        (er hard? 'compare-regex-captures
            "The results do not have the number ~x0." (first object)))
       ((when (equal (cdr result) '(:rejected)))
        (compare-regex-captures-objects
         (cdr objects) (cdr results) order ver most
         (update-nth 5 (+ 1 (nth 5 counts)) counts)
         shown1 shown2))
       ((unless (equal (len texts) (len (cdr result))))
        (er hard? 'compare-regex-captures "Malformed: ~x0." result))
       (regex (compare-regex-captures-regex (second object)))
       ((unless (and (regular-expression-p regex)
                     (code-point-list-listp texts)))
        (er hard? 'compare-regex-captures "Malformed: ~x0." object))
       (groups (compare-regex-captures-greatest
                (regular-expression-group-indices regex)))
       ((mv n1 n2 n3 shown1 shown2)
        (compare-regex-captures-texts object regex groups texts
                                      (cdr result) order ver most
                                      shown1 shown2))
       (counts (list (+ 1 (first counts))
                     (+ (len texts) (second counts))
                     (+ n1 (third counts))
                     (+ n2 (fourth counts))
                     (+ n3 (fifth counts))
                     (sixth counts))))
    (compare-regex-captures-objects (cdr objects) (cdr results) order ver
                                    most counts shown1 shown2)))

(defun compare-regex-captures-files (filenames objects order ver most state)
  (declare (xargs :stobjs state))
  (b* (((when (endp filenames)) state)
       ((mv results state)
        (acl2::read-file-objects (car filenames) state))
       ((unless (and (consp results)
                     (equal (len results) (len objects))))
        (prog2$ (er hard? 'compare-regex-captures
                    "Cannot read ~x0, or it has another length."
                    (car filenames))
                state))
       (- (cw "~%~s0:~%" (car filenames)))
       (counts (compare-regex-captures-objects objects results order ver
                                               most '(0 0 0 0 0 0) 0 0))
       (- (cw "~x0 regular expressions, ~x1 texts: the same match and the ~
               same stretches of the groups on ~x2; the same match and ~
               other stretches on ~x3; another match on ~x4.  Rejected ~
               by the engine: ~x5.~%"
              (first counts) (second counts) (third counts)
              (fourth counts) (fifth counts) (sixth counts))))
    (compare-regex-captures-files (cdr filenames) objects order ver most
                                  state)))

; Compare the regular expressions of a file with the results
; of the engines, one file for each engine, in an order.  For example:
;   (compare-regex-captures (match-order-rejecting) (version-v16.0.0)
;                           "/tmp/trees.lsp"
;                           '("/tmp/results-1.lsp" "/tmp/results-2.lsp")
;                           10
;                           state)
; For each engine it prints the first texts on which the match is the same
; and the stretches of the groups are not, and the first texts
; on which the match is not the same, up to the given number of each,
; and then the numbers.

(defun compare-regex-captures (order ver trees-filename results-filenames
                                     most state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects trees-filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'compare-regex-captures "Cannot read ~x0."
                    trees-filename)
                state)))
    (compare-regex-captures-files results-filenames objects order ver most
                                  state)))
