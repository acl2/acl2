; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "TSET")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "std/stobjs/absstobjs" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "set-defs")
(include-book "in-defs")
(include-book "insert-defs")
(include-book "delete-defs")
(include-book "cardinality-defs")
(include-book "to-oset-defs")
(include-book "union-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/osets/top" :dir :system))

(local (include-book "kestrel/alists-light/alistp" :dir :system))
(local (include-book "kestrel/alists-light/assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/remove-assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/strip-cars" :dir :system))
(local (include-book "kestrel/data/utilities/alist" :dir :system))
(local (include-book "kestrel/data/utilities/merge-sort-lexorder" :dir :system))

(local (include-book "set"))
(local (include-book "insert"))
(local (include-book "delete"))
(local (include-book "cardinality"))
(local (include-book "to-oset"))
(local (include-book "union"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Library extensions

(defruled count-keys-becomes-cardinality-of-from-list-of-strip-cars
  (implies (alistp alist)
           (equal (count-keys alist)
                  (cardinality (from-list (strip-cars alist)))))
  :induct (count-keys alist)
  :enable (count-keys
           acl2::fix
           cardinality-of-insert
           data::hons-remove-assoc-becomes-remove-assoc-equal))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc hset
  :parents (tset)
  :short "A @(see acl2::stobj) whose value is logically a @(see tset)
          and which executes as a hash table."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an abstract stobj (see @(see acl2::defabsstobj)).
     Logically, its value is a tset,
     and each operation on it is the corresponding tset operation,
     so reasoning about code that uses the stobj is reasoning about tsets.
     In execution, it is a hash table with test @('equal'):
     membership, insertion, and deletion take expected constant time.")
   (xdoc::h3 "Operations")
   (xdoc::p
    "The recognizer @('hsetp') is logically @(tsee setp),
     and @('create-hset') is logically @('(empty)').")
   (xdoc::desc
    "@('(hset-fix hset)')"
    (xdoc::p
     "Logically @('(fix hset)'); in execution, the identity.
      Unlike @(tsee fix), this takes and returns the stobj.
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hset-in x hset)')"
    (xdoc::p
     "Logically @('(in x hset)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hset-insert x hset)')"
    (xdoc::p
     "Logically @('(insert x hset)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hset-delete x hset)')"
    (xdoc::p
     "Logically @('(delete x hset)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hset-cardinality hset)')"
    (xdoc::p
     "Logically @('(cardinality hset)').
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hset-emptyp hset)')"
    (xdoc::p
     "Logically @('(emptyp hset)').
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hset-clear hset)')"
    (xdoc::p
     "Logically @('(empty)').
      The table keeps its capacity."))
   (xdoc::desc
    "@('(hset-union set hset)')"
    (xdoc::p
     "Insert each element of the ordinary tset @('set').
      Logically @('(union set hset)').
      Time: expected @($O(n)$), where @($n$) is the cardinality of @('set')."))
   (xdoc::desc
    "@('(hset-freeze hset)')"
    (xdoc::p
     "Return the contents as an ordinary tset object, rather than a stobj.
      Logically @('(fix hset)').
      Time: @($O(n \\log n)$)."))
   (xdoc::desc
    "@('(hset-thaw set hset)')"
    (xdoc::p
     "Replace the contents with those of the ordinary tset @('set').
      Logically @('(fix set)').
      Time: expected @($O(n)$), where @($n$) is the cardinality of @('set'),
      plus the time to clear the previous contents."))))

;;;;;;;;;;;;;;;;;;;;

;; The foundation: a hash table that maps each element of the set to t.
(defstobj hset$c
  (hset-ht$c :type (hash-table equal))
  :inline t)

(define hset-insert$c (x hset$c)
  :returns hset$c
  (hset-ht$c-put x t hset$c))

(define hset-emptyp$c (hset$c)
  (equal (hset-ht$c-count hset$c) 0))

(define hset-freeze$c (hset$c)
  (from-oset (hset-ht$c-keys hset$c)))

(define hset-clear$a ((set setp))
  (declare (ignore set))
  (empty))

;; Logically, the table is an alist in which the first pair for a key shadows
;; any later ones. The set is its keys.
(defund-nx hset$corr (hset$c set)
  (and (alistp (nth 0 hset$c))
       (equal set (from-oset (hset-ht$c-keys hset$c)))))

;;;;;;;;;;;;;;;;;;;;

(encapsulate ()
  (local
   (in-theory (enable hset-insert$c
                      hset-emptyp$c
                      hset-freeze$c
                      hset-clear$a
                      hset$corr
                      (:e empty)
                      equal-of-cardinality-and-0-becomes-emptyp
                      count-keys-becomes-cardinality-of-from-list-of-strip-cars
                      data::alist-keys-becomes-strip-cars
                      data::hons-assoc-equal-becomes-assoc-equal
                      data::hons-remove-assoc-becomes-remove-assoc-equal
                      acl2::member-equal-of-strip-cars-iff-assoc-equal)))

  (stobjs::defabsstobj-events hset
    :foundation hset$c
    :recognizer (hsetp :logic setp :exec hset$cp)
    :creator (create-hset :logic empty$inline :exec create-hset$c)
    :corr-fn hset$corr
    :exports
    ((hset-in :logic in$inline :exec hset-ht$c-boundp)
     (hset-insert :logic insert$inline :exec hset-insert$c)
     (hset-delete :logic delete$inline :exec hset-ht$c-rem)
     (hset-cardinality :logic cardinality$inline :exec hset-ht$c-count)
     (hset-emptyp :logic emptyp$inline :exec hset-emptyp$c)
     (hset-clear :logic hset-clear$a :exec hset-ht$c-clear)
     (hset-freeze :logic fix$inline :exec hset-freeze$c))))

;;;;;;;;;;;;;;;;;;;;

(define hset-fix (hset)
  :returns hset
  (mbe :logic (non-exec (fix hset))
       :exec hset)
  :inline t
  :enabled t)

;;;;;;;;;;;;;;;;;;;;

(define hset-union-loop ((list true-listp) hset)
  :returns hset
  (if (acl2::endp list)
      (hset-fix hset)
    (let ((hset (hset-insert (first list) hset)))
      (hset-union-loop (rest list) hset))))

(local
 (defrule hset-union-loop-becomes-insert-all
   (equal (hset-union-loop list hset)
          (insert-all list hset))
   :induct t
   :enable hset-union-loop))

(define hset-union ((set setp) hset)
  :returns hset
  (mbe :logic (non-exec (union set hset))
       :exec (hset-union-loop (to-oset set) hset))
  :enabled t)

(define hset-thaw ((set setp) hset)
  :returns hset
  (mbe :logic (non-exec (fix set))
       :exec (let ((hset (hset-clear hset)))
               (hset-union set hset)))
  :enabled t
  :guard-hints (("Goal" :in-theory (enable hset-clear$a))))
