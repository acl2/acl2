; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "DATA")

(include-book "std/util/defrule" :dir :system)
(include-book "std/osets/defs" :dir :system)

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/osets/top" :dir :system))
(local (include-book "defsort/remove-dups" :dir :system))

(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "kestrel/lists-light/evens-and-odds" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/revappend" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The keys of a stobj hash-table field are defined in terms of
;; merge-sort-lexorder and remove-adjacent-duplicates, which together are
;; set::mergesort.

;; A non-tail-recursive merge, to which merge-lexorder reduces.
(local
 (defun merge-lexorder-nt (l1 l2)
   (declare (xargs :measure (+ (len l1) (len l2))))
   (cond ((endp l1) l2)
         ((endp l2) l1)
         ((lexorder (car l1) (car l2))
          (cons (car l1) (merge-lexorder-nt (cdr l1) l2)))
         (t (cons (car l2) (merge-lexorder-nt l1 (cdr l2)))))))

(local
 (defrule merge-lexorder-becomes-revappend-of-merge-lexorder-nt
   (equal (acl2::merge-lexorder l1 l2 acc)
          (revappend acc (merge-lexorder-nt l1 l2)))
   :induct (acl2::merge-lexorder l1 l2 acc)
   :enable (acl2::merge-lexorder
            merge-lexorder-nt
            revappend)
   :disable acl2::revappend-of-cons))

;; Non-strict sortedness with respect to lexorder.
(local
 (defun lexorder-sortedp (l)
   (or (atom l)
       (atom (cdr l))
       (and (lexorder (car l) (cadr l))
            (lexorder-sortedp (cdr l))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defrule member-equal-of-merge-lexorder-nt
   (iff (member-equal x (merge-lexorder-nt l1 l2))
        (or (member-equal x l1)
            (member-equal x l2)))
   :induct (merge-lexorder-nt l1 l2)
   :enable (merge-lexorder-nt
            member-equal)))

(local
 (defrule member-equal-of-odds-when-not-member-equal-of-evens
   (implies (not (member-equal x (evens l)))
            (iff (member-equal x (odds l))
                 (member-equal x l)))
   :induct (evens l)
   :enable (evens
            odds
            member-equal)))

(local
 (defrule member-equal-of-merge-sort-lexorder
   (iff (member-equal x (acl2::merge-sort-lexorder l))
        (member-equal x l))
   :induct (acl2::merge-sort-lexorder l)
   :enable acl2::merge-sort-lexorder))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defrule lexorder-sortedp-of-merge-lexorder-nt
   (implies (and (lexorder-sortedp l1)
                 (lexorder-sortedp l2))
            (lexorder-sortedp (merge-lexorder-nt l1 l2)))
   :induct (merge-lexorder-nt l1 l2)
   :enable merge-lexorder-nt))

(local
 (defrule lexorder-sortedp-of-merge-sort-lexorder
   (lexorder-sortedp (acl2::merge-sort-lexorder l))
   :induct (acl2::merge-sort-lexorder l)
   :enable acl2::merge-sort-lexorder))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(local
 (defrule car-of-remove-adjacent-duplicates
   (equal (car (acl2::remove-adjacent-duplicates l))
          (car l))
   :induct (acl2::remove-adjacent-duplicates l)
   :enable acl2::remove-adjacent-duplicates))

(local
 (defrule setp-of-remove-adjacent-duplicates-when-lexorder-sortedp
   (implies (lexorder-sortedp l)
            (setp (acl2::remove-adjacent-duplicates l)))
   :induct (acl2::remove-adjacent-duplicates l)
   :enable (acl2::remove-adjacent-duplicates
            setp
            <<)))

(local
 (defrule in-of-remove-adjacent-duplicates-of-merge-sort-lexorder
   (equal (set::in x (acl2::remove-adjacent-duplicates
                       (acl2::merge-sort-lexorder l)))
          (and (member-equal x l) t))
   :enable set::in-to-member))

(defrule remove-adjacent-duplicates-of-merge-sort-lexorder
  (equal (acl2::remove-adjacent-duplicates (acl2::merge-sort-lexorder l))
         (set::mergesort l))
  :enable (set::double-containment-no-backchain-limit
           set::pick-a-point-subset-strategy))
