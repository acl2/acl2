; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the function regex-new of the book construction:
; a text with a pattern, a text for each of the three kinds of errors,
; and texts for which the result depends on one of the two versions
; of Unicode and not on the other.
; The examples that do not depend on a version are checked
; for the same supported version as both.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../construction")

(include-book "std/testing/assert-bang" :dir :system)

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text is written as strings of ASCII characters
; and scalar values, one after the other.

(defun scalars (parts)
  (cond ((endp parts) nil)
        ((stringp (car parts))
         (append (acl2::string=>nats (car parts))
                 (scalars (cdr parts))))
        (t (cons (car parts) (scalars (cdr parts))))))

; The reason for which regex-new returns no pattern for a text,
; or nil if it returns one.  STD-VER is the version of Unicode
; of the Rust standard library and VER that of the tables of the crate.

(defun reason-fn (text std-ver ver)
  (b* ((result (regex-new text std-ver ver)))
    (and (fty::reserrp result)
         (fty::reserr->info result))))

(defmacro reason (std-ver ver &rest parts)
  `(reason-fn (scalars (list ,@parts)) ,std-ver ,ver))

(defmacro assert-in-all-versions (form)
  `(progn (assert! (let ((ver (unicode::version-v16.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v17.0.0))) ,form))
          (assert! (let ((ver (unicode::version-v18.0.0))) ,form))))

(defconst *v16* (unicode::version-v16.0.0))

(defconst *v17* (unicode::version-v17.0.0))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A text with a pattern: the result is the pattern of the text.

(assert-in-all-versions
 (and (equal (regex-new (scalars (list "(?i)a|\\pL+")) ver ver)
             (regex-text-to-pattern (scalars (list "(?i)a|\\pL+")) ver))
      (not (reason ver ver "(?i)a|\\pL+"))
      (not (reason ver ver ""))))

; A text that the parser rejects, and one whose tree has no pattern.

(assert-in-all-versions
 (and (equal (reason ver ver "(a") :no-tree)
      (equal (reason ver ver "a{3,2}") :repetition-count-invalid)
      (equal (reason ver ver "(?<n>a)(?<n>b)") :group-name-duplicate)))

; Patterns with no translation: a Unicode class that the crate
; does not have (it has the class of a name with spaces),
; and what could match a stretch that is not UTF-8
; where the Unicode mode is off.

(assert-in-all-versions
 (and (equal (reason ver ver "\\p{Foo}") :no-translation)
      (equal (reason ver ver "\\p{gc=Foo}") :no-translation)
      (not (reason ver ver "\\p{ Greek }"))
      (equal (reason ver ver "(?-u)\\pL") :no-translation)
      (equal (reason ver ver "(?-u:\\xFF)") :no-translation)
      (not (reason ver ver "(?-u:\\x7F)"))
      (equal (reason ver ver "(?-u:[^a])") :no-translation)
      (equal (reason ver ver "(?-u:.)") :no-translation)
      (equal (reason ver ver "(?-u:\\W)") :no-translation)
      (not (reason ver ver "(?-u:\\w)"))))

; A pattern that is too big for the crate has a pattern here.

(assert-in-all-versions
 (not (reason ver ver "a{1000000}")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The names of the groups follow the version of the standard library.
; U+10940 is a letter that Unicode has from its version 17.0.0.

(assert! (equal (reason *v16* *v16* "(?<" #x10940 ">a)")
                :group-name-invalid))

(assert! (equal (reason *v16* *v17* "(?<" #x10940 ">a)")
                :group-name-invalid))

(assert! (not (reason *v17* *v16* "(?<" #x10940 ">a)")))

; The Unicode classes follow the version of the tables of the crate.
; Sidetic is a script that Unicode has from its version 17.0.0.

(assert! (equal (reason *v16* *v16* "\\p{sc=Sidetic}") :no-translation))

(assert! (equal (reason *v17* *v16* "\\p{sc=Sidetic}") :no-translation))

(assert! (not (reason *v16* *v17* "\\p{sc=Sidetic}")))

(assert! (equal (reason *v17* *v16* "\\p{Age=17.0}") :no-translation))

(assert! (not (reason *v16* *v17* "\\p{Age=17.0}")))
