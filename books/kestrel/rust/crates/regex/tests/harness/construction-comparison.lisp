; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../../construction")
(include-book "grammar-recognizer")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ACL2 side of the comparison of the function regex-new
; (the book construction) with Regex::new of the crate
; (see README.md in this directory).
; It reads the same files as the book abstraction-comparison,
; which the program of the directory regex-driver writes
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
; where new is :ok if Regex::new accepts the text,
; :syntax if it rejects it with a syntax error,
; and :too-big if it rejects it because the compiled pattern is too big;
; the syntax tree parsed is not read here.
; An object of the second form is of a text that the parser
; of the crate rejects, and so Regex::new with a syntax error:
; the program checks that.
; For each text the function is checked to return
;
; - a pattern, if Regex::new accepts the text
;   or rejects it as too big;
; - the error :no-translation, if the parser of the crate
;   accepts the text and Regex::new rejects it with a syntax error;
; - another error, if the parser of the crate rejects the text.
;
; The functions here are not in the manual:
; they are tools for testing, not part of the library.

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; COUNTS is a list of eight numbers, in four pairs,
; each of the texts for which the function returns what it should
; and of those for which it does not, which are errors:
; the texts that Regex::new accepts; those that it rejects as too big;
; those that the parser of the crate accepts
; and that it rejects with a syntax error;
; and those that the parser of the crate rejects.

(defun regex-harness-construction-object (object std-ver ver counts)
  (b* (((unless (and (true-listp object)
                     (nat-listp (second object))
                     (or (and (equal (len object) 5)
                              (eq (third object) :accepted)
                              (member-eq (fifth object)
                                         '(:ok :syntax :too-big)))
                         (and (equal (len object) 3)
                              (stringp (third object))))))
        (prog2$ (er hard? 'regex-harness-construction-compare
                    "Malformed: ~x0." object)
                counts))
       (number (first object))
       (new (if (eq (third object) :accepted)
                (fifth object)
              :rejected))
       (pattern (regex-new (second object) std-ver ver))
       (reason (and (fty::reserrp pattern)
                    (fty::reserr->info pattern)))
       (index (case new
                (:ok 0)
                (:too-big 2)
                (:syntax 4)
                (t 6)))
       (ok (case new
             ((:ok :too-big) (not (fty::reserrp pattern)))
             (:syntax (eq reason :no-translation))
             (t (and (fty::reserrp pattern)
                     (not (eq reason :no-translation))))))
       ((when ok) (regex-harness-grammar-count index counts)))
    (prog2$
     (cw "~x0: Regex::new: ~x1; the function returns ~x2.~%"
         number new (if (fty::reserrp pattern) pattern :a-pattern))
     (regex-harness-grammar-count (+ 1 index) counts))))

(defun regex-harness-construction-objects (channel std-ver ver counts state)
  (declare (xargs :stobjs state))
  (b* (((mv eof object state) (read-object channel state))
       ((when eof) (mv counts state))
       (counts
        (regex-harness-construction-object object std-ver ver counts)))
    (regex-harness-construction-objects channel std-ver ver counts state)))

; Compare the texts of a file.  For example:
;   (regex-harness-construction-compare (unicode::version-v17.0.0)
;                                       (unicode::version-v16.0.0)
;                                       "/data/regex-trees.lsp"
;                                       state)
; The first version of Unicode is that of the Rust standard library
; that the program was built with, which the file starts with:
; the function stops if the file has another one.
; The second is that of the tables of the crate.
; It prints a line for each error, and the numbers.

(defun regex-harness-construction-compare (std-ver ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv channel state) (open-input-channel filename :object state))
       ((unless channel)
        (prog2$ (er hard? 'regex-harness-construction-compare
                    "Cannot read ~x0." filename)
                state))
       ((mv eof start state) (read-object channel state))
       ((unless (and (not eof)
                     (equal start
                            (list :standard-library-unicode
                                  (unicode::version-string std-ver)))))
        (b* ((state (close-input-channel channel state)))
          (prog2$ (er hard? 'regex-harness-construction-compare
                      "The file ~x0 does not start with the version ~x1 ~
                       of Unicode of the standard library."
                      filename (unicode::version-string std-ver))
                  state)))
       ((mv counts state)
        (regex-harness-construction-objects
         channel std-ver ver (make-list 8 :initial-element 0) state))
       (state (close-input-channel channel state))
       (- (cw "Accepted by Regex::new: ~x0 with a pattern, ~x1 with none.~%~
               Rejected by Regex::new as too big: ~
               ~x2 with a pattern, ~x3 with none.~%~
               Accepted by the parser of the crate ~
               and rejected by Regex::new with a syntax error: ~
               ~x4 with the error :no-translation, ~x5 with another result.~%~
               Rejected by the parser of the crate: ~
               ~x6 with another error, ~x7 with another result.~%"
              (nth 0 counts) (nth 1 counts) (nth 2 counts) (nth 3 counts)
              (nth 4 counts) (nth 5 counts) (nth 6 counts) (nth 7 counts))))
    state))
