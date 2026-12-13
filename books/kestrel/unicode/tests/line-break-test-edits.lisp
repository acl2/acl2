; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)

(local (include-book "std/lists/top" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix natp min)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines the edits with which the data book of the test of the
; line breaking algorithm, LineBreakTest.txt, of a version of Unicode
; writes one of its tables as changes of the same table of the version
; before it.  The data books are ../data/v<version>/line-break-test, and
; the book line-break-test in this directory runs the test.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum line-break-test-edit
  :short "Fixtype of the edits of a table of the test of the line breaking
          algorithm."
  :long
  (xdoc::topstring
   (xdoc::p
    "A list of edits says how to make one list from another;
     see @(tsee line-break-test-apply-edits).
     An edit of the kind @(':keep') keeps the next @('count') items,
     one of the kind @(':drop') leaves the next @('count') items out,
     and one of the kind @(':add') puts in the items that it has."))
  (:keep ((count nat)))
  (:drop ((count nat)))
  (:add ((items acl2::true-list)))
  :pred line-break-test-edit-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist line-break-test-edit-list
  :short "Fixtype of lists of edits of a table of the test of the line
          breaking algorithm."
  :elt-type line-break-test-edit
  :true-listp t
  :elementp-of-nil nil
  :pred line-break-test-edit-listp)

;;;;;;;;;;;;;;;;;;;;

(define line-break-test-apply-edits
  ((edits line-break-test-edit-listp)
   (items true-listp))
  :returns (new-items true-listp)
  :short "Apply a list of edits to a table of the test of the line breaking
          algorithm."
  :long
  (xdoc::topstring
   (xdoc::p
    "The edits are applied in order, from the start of the list of items.
     An edit that keeps or drops @('count') items keeps or drops as many
     items as are left, if fewer than @('count') are left.
     The items that are left after the last edit are kept."))
  (b* ((items (true-list-fix items))
       ((when (endp edits)) items)
       (edit (car edits)))
    (line-break-test-edit-case
     edit
     :keep (b* ((count (min edit.count (len items))))
             (append (take count items)
                     (line-break-test-apply-edits (cdr edits)
                                                  (nthcdr count items))))
     :drop (line-break-test-apply-edits (cdr edits)
                                        (nthcdr edit.count items))
     :add (append edit.items
                  (line-break-test-apply-edits (cdr edits) items)))))

;;;;;;;;;;;;;;;;;;;;

; Examples of the three kinds of edits.

; One item is kept, two are dropped, one is added;
; the two items after the last edit are kept.

(assert-event
 (equal (line-break-test-apply-edits
         (list (line-break-test-edit-keep 1)
               (line-break-test-edit-drop 2)
               (line-break-test-edit-add '(9)))
         '(1 2 3 4 5))
        '(1 9 4 5)))

; Without edits, all the items are kept.

(assert-event
 (equal (line-break-test-apply-edits nil '(1 2 3 4 5))
        '(1 2 3 4 5)))

; An edit that keeps or drops more items than are left
; keeps or drops the items that are left.

(assert-event
 (equal (line-break-test-apply-edits
         (list (line-break-test-edit-keep 7)
               (line-break-test-edit-add '(9)))
         '(1 2 3 4 5))
        '(1 2 3 4 5 9)))

(assert-event
 (equal (line-break-test-apply-edits
         (list (line-break-test-edit-keep 4)
               (line-break-test-edit-drop 7))
         '(1 2 3 4 5))
        '(1 2 3 4)))
