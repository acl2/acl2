; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The types of the data of the two conformance tests
; of the Unicode Bidirectional Algorithm,
; which the books bidi-test and bidi-character-test read from
; the archives of ../data/tests/.


(in-package "UNICODE")

(include-book "../bidi-resolved-levels")

(include-book "std/strings/decimal" :dir :system)

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp)))


(fty::deflist bidi-class-list-list
  :short "Fixtype of lists of lists of bidirectional classes."
  :elt-type bidi-class-list
  :true-listp t
  :elementp-of-nil t
  :pred bidi-class-list-listp)


(fty::defprod bidi-test-group
  :short "Fixtype of groups of lines of the conformance test
          on bidirectional classes."
  :long
  (xdoc::topstring
   (xdoc::p
    "The lines of a group come one after the other in the file,
     under the same lines @('@Levels:') and @('@Reorder:'),
     which give the levels and the order of display,
     and they have the same set of paragraph directions.
     The inputs are the lists of classes of the lines."))
  ((levels bidi-level-option-list)
   (order nat-list)
   (directions nat)
   (inputs bidi-class-list-list))
  :pred bidi-test-group-p)


(fty::deflist bidi-test-group-list
  :short "Fixtype of lists of groups of lines of the conformance test
          on bidirectional classes."
  :elt-type bidi-test-group
  :true-listp t
  :elementp-of-nil nil
  :pred bidi-test-group-listp)


(fty::defprod bidi-character-test-line
  :short "Fixtype of the lines of the conformance test on characters."
  ((code-points code-point-list)
   (direction nat)
   (paragraph-level nat)
   (levels bidi-level-option-list)
   (order nat-list))
  :pred bidi-character-test-line-p)


(fty::deflist bidi-character-test-line-list
  :short "Fixtype of lists of lines of the conformance test on characters."
  :elt-type bidi-character-test-line
  :true-listp t
  :elementp-of-nil nil
  :pred bidi-character-test-line-listp)


; The levels that words of the files are: x for a character that rule X9
; removes, which has no level, and a natural number otherwise.  The first
; result is t if a word is neither.

(define bidi-test-levels ((words string-listp))
  :returns (mv (erp booleanp)
               (levels bidi-level-option-listp
                       :hints (("Goal" :induct t))))
  (b* (((when (endp words)) (mv nil nil))
       (word (acl2::str-fix (car words)))
       (level (str::strval word))
       ((unless (or level (equal word "x"))) (mv t nil))
       ((mv erp levels) (bidi-test-levels (cdr words))))
    (mv erp (cons level levels)))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks nil)
