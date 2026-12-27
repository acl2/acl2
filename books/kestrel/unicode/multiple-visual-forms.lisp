; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "normalization")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ multiple-visual-forms
  :parents (unicode)
  :short "The check for an entity that is referred to
          by identifiers of several visual forms,
          of Unicode Source Code Handling."
  :long
  (xdoc::topstring
   (xdoc::p
    "A computer language can take two identifiers that look different
     as the same identifier:
     @('so3') and @('SO3') in a language that ignores case,
     or the letter @('r') and
     U+1D493 MATHEMATICAL BOLD ITALIC SMALL R
     in a language that compares identifiers
     under Normalization Form KC.
     A reader may take them for the names of two things.
     [UTS #55, Section 5.1.4] gives one possible warning:
     that, in a code base, references to the same entity
     use different forms under Normalization Form C.
     @(tsee multiple-visual-forms-p) is that check
     for the references to one entity.")
   (xdoc::p
    "Which identifiers of a code base refer to the same entity
     depends on the computer language:
     on how it compares identifiers and on its rules of scope.
     The library does not find them;
     the function takes the references as they are written."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define multiple-visual-forms-p ((references code-point-list-listp)
                                 (ver versionp))
  :returns (yes/no booleanp)
  :short "Check if the references to one entity
          do not all have the same form under Normalization Form C,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first argument is the list of the identifiers,
     each a list of code points,
     by which a code base refers to one entity.
     The result is @('t') if two of them
     have different forms under Normalization Form C (see @(tsee nfc)):
     this is the warning of [UTS #55, Section 5.1.4].
     Two identifiers that differ only by a canonical equivalence,
     such as U+00E9 LATIN SMALL LETTER E WITH ACUTE
     and the letter @('e') followed by U+0301 COMBINING ACUTE ACCENT,
     have the same form, and give no warning."))
  (b* (((when (or (endp references)
                  (endp (cdr references))))
        nil))
    (or (not (equal (nfc (car references) ver)
                    (nfc (cadr references) ver)))
        (multiple-visual-forms-p (cdr references) ver)))
  :hooks (:fix))
