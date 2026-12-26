; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Examples of the check for an entity that is referred to by identifiers
; of several visual forms [UTS #55, Section 5.1.4].

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../multiple-visual-forms")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The two examples of the specification.  The identifiers so3 and SO3
; are the same in a language that ignores case, such as Ada.
; The letter r and U+1D493 MATHEMATICAL BOLD ITALIC SMALL R are the same
; in a language that compares identifiers under Normalization Form KC,
; such as Python.  Each pair has two forms under Normalization Form C.

(assert-in-all-versions
 (multiple-visual-forms-p '((#x73 #x6F #x33) (#x53 #x4F #x33)) ver))

(assert-in-all-versions
 (multiple-visual-forms-p '((#x1D493) (#x72) (#x1D493)) ver))

; U+00E9 LATIN SMALL LETTER E WITH ACUTE, and the letter e
; followed by U+0301 COMBINING ACUTE ACCENT, have one form.

(assert-in-all-versions
 (not (multiple-visual-forms-p '((#xE9) (#x65 #x301) (#xE9)) ver)))

; One reference, or none, has one form; and the two different forms
; need not be next to each other in the list.

(assert-in-all-versions
 (and (not (multiple-visual-forms-p '((#x72)) ver))
      (not (multiple-visual-forms-p nil ver))
      (multiple-visual-forms-p '((#x72) (#x72) (#x52)) ver)
      (multiple-visual-forms-p '((#x72) (#x52) (#x72)) ver)))
