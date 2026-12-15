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

; This book defines the edits with which a data book of the tests of
; Unicode of a version writes one of its tables of test data as changes
; of the same table of the version before it.  The data books that use
; them are ../data/v<version>/line-break-test, for LineBreakTest.txt, and
; ../data/v<version>/idna-test, for IdnaTestV2.txt; the books
; line-break-test and idna-test in this directory run the tests.
; It also defines how a data book writes a field of an item of a table
; that is the same as that field of the item before, which the books
; ../data/v<version>/idna-test do.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum test-data-edit
  :short "Fixtype of the edits of a table of test data."
  :long
  (xdoc::topstring
   (xdoc::p
    "A list of edits says how to make one list from another;
     see @(tsee test-data-apply-edits).
     An edit of the kind @(':keep') keeps the next @('count') items,
     one of the kind @(':drop') leaves the next @('count') items out,
     and one of the kind @(':add') puts in the items that it has."))
  (:keep ((count nat)))
  (:drop ((count nat)))
  (:add ((items acl2::true-list)))
  :pred test-data-edit-p)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist test-data-edit-list
  :short "Fixtype of lists of edits of a table of test data."
  :elt-type test-data-edit
  :true-listp t
  :elementp-of-nil nil
  :pred test-data-edit-listp)

;;;;;;;;;;;;;;;;;;;;

(define test-data-apply-edits
  ((edits test-data-edit-listp)
   (items true-listp))
  :returns (new-items true-listp)
  :short "Apply a list of edits to a table of test data."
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
    (test-data-edit-case
     edit
     :keep (b* ((count (min edit.count (len items))))
             (append (take count items)
                     (test-data-apply-edits (cdr edits)
                                            (nthcdr count items))))
     :drop (test-data-apply-edits (cdr edits)
                                  (nthcdr edit.count items))
     :add (append edit.items
                  (test-data-apply-edits (cdr edits) items)))))

;;;;;;;;;;;;;;;;;;;;

; Examples of the three kinds of edits.

; One item is kept, two are dropped, one is added;
; the two items after the last edit are kept.

(assert-event
 (equal (test-data-apply-edits
         (list (test-data-edit-keep 1)
               (test-data-edit-drop 2)
               (test-data-edit-add '(9)))
         '(1 2 3 4 5))
        '(1 9 4 5)))

; Without edits, all the items are kept.

(assert-event
 (equal (test-data-apply-edits nil '(1 2 3 4 5))
        '(1 2 3 4 5)))

; An edit that keeps or drops more items than are left
; keeps or drops the items that are left.

(assert-event
 (equal (test-data-apply-edits
         (list (test-data-edit-keep 7)
               (test-data-edit-add '(9)))
         '(1 2 3 4 5))
        '(1 2 3 4 5 9)))

(assert-event
 (equal (test-data-apply-edits
         (list (test-data-edit-keep 4)
               (test-data-edit-drop 7))
         '(1 2 3 4 5))
        '(1 2 3 4)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define test-data-fill-fields ((fields true-listp) (before true-listp))
  :returns (new-fields true-listp)
  :short "Put back the fields of an item of a table of test data
          that are written as the same as those of the item before."
  :long
  (xdoc::topstring
   (xdoc::p
    "A field that is the symbol @('=') stands for the field
     at the same position in @('before')."))
  (if (endp fields)
      nil
    (cons (if (eq (car fields) '=)
              (car before)
            (car fields))
          (test-data-fill-fields (cdr fields) (cdr before)))))

;;;;;;;;;;;;;;;;;;;;

(define test-data-fill-repeats ((items true-listp) (before true-listp))
  :returns (new-items true-listp)
  :short "Put back the fields of the items of a table of test data
          that are written as the same as those of the item before."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each item is a list of fields,
     and a field that is the symbol @('=') stands for
     the field at the same position in the item before,
     once that item has its fields back.
     @('Before') is the item before the first one."))
  (b* (((when (endp items)) nil)
       (item (test-data-fill-fields (true-list-fix (car items)) before)))
    (cons item (test-data-fill-repeats (cdr items) item))))

;;;;;;;;;;;;;;;;;;;;

; An example: the second item repeats the second field of the first, and
; the third repeats it again, through the second.

(assert-event
 (equal (test-data-fill-repeats '((a b c) (d = e) (f = =)) nil)
        '((a b c) (d b e) (f b e))))
