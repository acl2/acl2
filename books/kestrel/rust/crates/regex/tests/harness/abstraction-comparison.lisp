; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../abstraction")
(include-book "../../syntax-tree-patterns")
(include-book "grammar-recognizer")
(include-book "tree-reader")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the comparison of the pattern of a text
; (the function regex-text-to-pattern of the book abstraction)
; with the syntax tree that the parser of the crate regex-syntax
; makes of the text (see README.md in this directory).
; It reads what the program of the directory regex-driver writes
; with the word trees: first the object
;
;   (:standard-library-unicode version)
;
; with the version of Unicode of the Rust standard library, a string,
; and then one object for each text,
;
;   (number (scalar ...) :accepted parsed new)
;   (number (scalar ...) kind)
;
; where parsed is the syntax tree of the crate with its comments,
; in the notation that the book tree-reader reads;
; new is what Regex::new does with the text, which is not read here
; (see the book construction-comparison);
; and kind is the name of the kind of the error of the parser, a string.
; For each text it checks these things:
;
; - if the parser of the crate accepts the text,
;   the function returns a pattern, and that pattern is the one
;   that the tree of the crate stands for
;   (the function regex-ast-ast-to-pattern
;   of the book syntax-tree-patterns);
; - if the parser of the crate rejects the text,
;   the function returns an error, which is :no-tree
;   or the keyword of a side condition.
;
; It also counts the texts that both reject for a side condition
; with the same kind of error, and with two different kinds,
; and prints a line for each of the second.
; The second is not an error of the function:
; a text can break two side conditions,
; and the parser of the crate reports the first one that it meets.
;
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The keyword of the function for each kind of error of the parser
; of the crate that is for a side condition
; (the kinds of the constant *regex-harness-grammar-kinds*).

(defconst *regex-harness-abstraction-kinds*
  '(("ClassRangeInvalid" . :class-range-invalid)
    ("ClassRangeLiteral" . :class-range-literal)
    ("DecimalInvalid" . :decimal-invalid)
    ("EscapeHexInvalid" . :escape-hex-invalid)
    ("FlagDuplicate" . :flag-duplicate)
    ("GroupNameDuplicate" . :group-name-duplicate)
    ("GroupNameInvalid" . :group-name-invalid)
    ("NestLimitExceeded" . :nest-limit-exceeded)
    ("RepetitionCountInvalid" . :repetition-count-invalid)
    ("SpecialWordBoundaryUnrecognized"
     . :special-word-boundary-unrecognized)))

; COUNTS is a list of six numbers: the texts that the parser
; of the crate accepts, for which the function returns the pattern
; of the tree of the crate, and for which it returns something else,
; which are errors; and the texts that the parser of the crate rejects,
; for which the function returns :no-tree, the keyword of the kind
; of the error of the crate, the keyword of another side condition,
; and something else, which are errors.
; KINDS has, for the fourth number, the texts of each kind.

(defun regex-harness-abstraction-object (object std-ver counts kinds)
  (b* (((unless (and (true-listp object)
                     (nat-listp (second object))
                     (or (and (equal (len object) 5)
                              (eq (third object) :accepted))
                         (and (equal (len object) 3)
                              (stringp (third object))))))
        (prog2$ (er hard? 'regex-harness-abstraction-compare
                    "Malformed: ~x0." object)
                (mv counts kinds)))
       (number (first object))
       (verdict (third object))
       (pattern (regex-text-to-pattern (second object) std-ver))
       (reason (and (fty::reserrp pattern)
                    (fty::reserr->info pattern)))
       ((when (eq verdict :accepted))
        (b* ((tree (regex-harness-ast-with-comments (fourth object)))
             ((unless (regex-ast-with-commentsp tree))
              (prog2$ (er hard? 'regex-harness-abstraction-compare
                          "Malformed: ~x0." object)
                      (mv counts kinds)))
             (expected (regex-ast-ast-to-pattern
                        (regex-ast-with-comments->ast tree)))
             ((when (equal pattern expected))
              (mv (regex-harness-grammar-count 0 counts) kinds)))
          (prog2$
           (cw "~x0: accepted by the crate; the function returns ~x1 ~
                and the tree of the crate is ~x2.~%"
               number pattern expected)
           (mv (regex-harness-grammar-count 1 counts) kinds))))
       ((when (eq reason :no-tree))
        (mv (regex-harness-grammar-count 2 counts) kinds))
       (pair (assoc-equal verdict *regex-harness-abstraction-kinds*))
       ((when (and pair (eq reason (cdr pair))))
        (mv (regex-harness-grammar-count 3 counts)
            (regex-harness-grammar-kind-count verdict kinds)))
       ((when (and pair
                   (rassoc-eq reason *regex-harness-abstraction-kinds*)))
        (prog2$
         (cw "~x0: rejected by the crate as ~s1 and by the function ~
              as ~x2.~%"
             number verdict reason)
         (mv (regex-harness-grammar-count 4 counts) kinds))))
    (prog2$
     (cw "~x0: rejected by the crate as ~s1; the function returns ~x2.~%"
         number verdict pattern)
     (mv (regex-harness-grammar-count 5 counts) kinds))))

(defun regex-harness-abstraction-objects (channel std-ver counts kinds state)
  (declare (xargs :stobjs state))
  (b* (((mv eof object state) (read-object channel state))
       ((when eof) (mv counts kinds state))
       ((mv counts kinds)
        (regex-harness-abstraction-object object std-ver counts kinds)))
    (regex-harness-abstraction-objects channel std-ver counts kinds state)))

; Compare the texts of a file.  For example:
;   (regex-harness-abstraction-compare (unicode::version-v17.0.0)
;                                      "/data/regex-trees.lsp"
;                                      state)
; The version of Unicode is that of the Rust standard library
; that the program was built with, which the file starts with:
; the function stops if the file has another one.
; It prints a line for each error, and the numbers.

(defun regex-harness-abstraction-compare (std-ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-input-channel filename :object state))
       ((unless channel)
        (prog2$ (er hard? 'regex-harness-abstraction-compare
                    "Cannot read ~x0." filename)
                state))
       ((mv eof start state) (read-object channel state))
       ((unless (and (not eof)
                     (equal start
                            (list :standard-library-unicode
                                  (unicode::version-string std-ver)))))
        (b* ((state (close-input-channel channel state)))
          (prog2$ (er hard? 'regex-harness-abstraction-compare
                      "The file ~x0 does not start with the version ~x1 ~
                       of Unicode of the standard library."
                      filename (unicode::version-string std-ver))
                  state)))
       ((mv counts kinds state)
        (regex-harness-abstraction-objects
         channel std-ver (make-list 6 :initial-element 0) nil state))
       (state (close-input-channel channel state))
       (- (cw "Accepted by the parser of the crate: ~
               ~x0 with the pattern of the tree of the crate, ~
               ~x1 with another result.~%~
               Rejected by the parser of the crate: ~x2 with no tree; ~
               ~x3 for the same side condition; ~
               ~x4 for another side condition; ~
               ~x5 with another result.~%~
               The kinds of the errors for the same side condition: ~x6.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
              (nth 4 counts) (nth 5 counts) kinds)))
    state))
