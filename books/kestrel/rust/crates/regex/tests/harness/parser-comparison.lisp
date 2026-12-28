; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../parser")
(include-book "grammar-recognizer")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the comparison of the parser of the patterns
; (the function regex-parse of the book parser)
; with the parser of the crate regex-syntax
; (see README.md in this directory).
; It reads the same files as the comparison of the grammar,
; with one object for each text,
;
;   (number (scalar ...) verdict)
;
; where verdict is :accepted if the parser of the crate accepts the text
; and otherwise the name of the kind of its error, a string.
; For each text it checks these things:
;
; - if the parser of the crate accepts the text,
;   the function regex-parse returns a tree;
; - if the function returns a tree and the parser of the crate
;   rejects the text, the error is of one of the kinds of the side
;   conditions that the function does not apply
;   (the constant *regex-harness-grammar-kinds*);
; - a tree that the function returns is a tree of the rule pattern
;   of the grammar, and its terminals are the text;
; - the function returns a tree only if the tool of the book
;   grammar-recognizer finds one, and, for a text whose mode
;   is :off or :on, if that tool finds one.
;
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; COUNTS is a list of eight numbers: the texts that the parser
; of the crate accepts, for which the function returns a tree,
; and for which it returns none, which are errors;
; the texts that the parser of the crate rejects,
; for which the function returns no tree, a tree with an error
; of one of the kinds, and a tree with another kind, which are errors;
; the trees that are not of the grammar or not of the text,
; which are errors; the texts on which the function and the tool
; do not agree, which are errors; and the texts whose mode is :any.
; KINDS has, for the fourth number, the texts of each kind.

(defun regex-harness-parser-objects (objects counts kinds)
  (b* (((when (endp objects)) (mv counts kinds))
       (object (car objects))
       ((unless (and (true-listp object)
                     (equal (len object) 3)
                     (nat-listp (second object))
                     (or (eq (third object) :accepted)
                         (stringp (third object)))))
        (prog2$ (er hard? 'regex-harness-parser-compare
                    "Malformed: ~x0." object)
                (mv counts kinds)))
       (number (first object))
       (nats (second object))
       (verdict (third object))
       (tree (regex-parse nats))
       (tree-p (not (fty::reserrp tree)))
       (mode (regex-harness-grammar-mode nats))
       (counts (if (eq mode :any)
                   (regex-harness-grammar-count 7 counts)
                 counts))
       (found (regex-harness-grammar-accepts nats mode))
       (counts (if (if (eq mode :any)
                       (or found (not tree-p))
                     (iff found tree-p))
                   counts
                 (prog2$
                  (cw "~x0: the parser and the tool do not agree ~
                       in the mode ~x1.~%"
                      number mode)
                  (regex-harness-grammar-count 6 counts))))
       (counts (if (or (not tree-p)
                       (and (regex-cst-matchp tree "pattern")
                            (equal (abnf::tree->string tree) nats)))
                   counts
                 (prog2$
                  (cw "~x0: the tree is not one of the grammar ~
                       for the text.~%"
                      number)
                  (regex-harness-grammar-count 5 counts))))
       ((when (eq verdict :accepted))
        (prog2$
         (and (not tree-p)
              (cw "~x0: accepted by the crate, not parsed.~%" number))
         (regex-harness-parser-objects
          (cdr objects)
          (regex-harness-grammar-count (if tree-p 0 1) counts)
          kinds)))
       ((unless tree-p)
        (regex-harness-parser-objects
         (cdr objects)
         (regex-harness-grammar-count 2 counts)
         kinds))
       ((when (member-equal verdict *regex-harness-grammar-kinds*))
        (regex-harness-parser-objects
         (cdr objects)
         (regex-harness-grammar-count 3 counts)
         (regex-harness-grammar-kind-count verdict kinds))))
    (prog2$
     (cw "~x0: parsed, rejected by the crate as ~s1.~%" number verdict)
     (regex-harness-parser-objects
      (cdr objects)
      (regex-harness-grammar-count 4 counts)
      kinds))))

; Compare the texts of a file.  For example:
;   (regex-harness-parser-compare "/data/regex-texts.lsp" state)
; It prints a line for each error, and the numbers.

(defun regex-harness-parser-compare (filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (consp objects))
        (prog2$ (er hard? 'regex-harness-parser-compare
                    "Cannot read ~x0." filename)
                state))
       ((mv counts kinds)
        (regex-harness-parser-objects
         objects (make-list 8 :initial-element 0) nil))
       (- (cw "Accepted by the parser of the crate: ~
               ~x0 parsed, ~x1 not parsed.~%~
               Rejected by the parser of the crate: ~x2 not parsed; ~
               ~x3 parsed, with a tree that breaks a side condition; ~
               ~x4 parsed, with another kind of error.~%~
               Trees that are not of the grammar or not of the text: ~x5.~%~
               Texts on which the parser and the tool do not agree: ~x6 ~
               (~x7 texts are neither with the flag x off ~
               nor with it on).~%~
               The kinds of the errors for the side conditions: ~x8.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
              (nth 4 counts) (nth 5 counts) (nth 6 counts) (nth 7 counts)
              kinds)))
    state))
