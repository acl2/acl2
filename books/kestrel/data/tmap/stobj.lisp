; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "TMAP")

(include-book "std/util/define" :dir :system)
(include-book "std/util/defrule" :dir :system)
(include-book "std/stobjs/absstobjs" :dir :system)
(include-book "xdoc/constructors" :dir :system)

(include-book "kestrel/data/tset/set-defs" :dir :system)
(include-book "kestrel/data/tset/insert-defs" :dir :system)

(include-book "map-defs")
(include-book "in-defs")
(include-book "keys-defs")
(include-book "lookup-defs")
(include-book "update-defs")
(include-book "delete-defs")
(include-book "size-defs")
(include-book "to-omap-defs")
(include-book "update-star-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "std/lists/sets" :dir :system))

(local (include-book "kestrel/alists-light/alistp" :dir :system))
(local (include-book "kestrel/alists-light/assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/remove-assoc-equal" :dir :system))
(local (include-book "kestrel/alists-light/strip-cars" :dir :system))
(local (include-book "kestrel/data/utilities/alist" :dir :system))
(local (include-book "kestrel/data/utilities/merge-sort-lexorder" :dir :system))
(local (include-book "kestrel/data/utilities/omap" :dir :system))

(local (include-book "kestrel/data/tset/insert" :dir :system))
(local (include-book "kestrel/data/tset/cardinality" :dir :system))
(local (include-book "kestrel/data/tset/stobj" :dir :system))

(local (include-book "map"))
(local (include-book "lookup"))
(local (include-book "update"))
(local (include-book "delete"))
(local (include-book "to-omap"))
(local (include-book "update-star"))
(local (include-book "extensionality"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc hmap
  :parents (tmap)
  :short "A @(see acl2::stobj) whose value is logically a @(see tmap)
          and which executes as a hash table."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the @(see tmap) analogue of @(tsee tset::hset).
     It is an abstract stobj (see @(see acl2::defabsstobj)).
     Logically, its value is a tmap,
     and each operation on it is the corresponding tmap operation,
     so reasoning about code that uses the stobj is reasoning about tmaps.
     In execution, it is a hash table with test @('equal'):
     lookup, update, and deletion take expected constant time.")
   (xdoc::h3 "Operations")
   (xdoc::p
    "The recognizer @('hmapp') is logically @(tsee mapp),
     and @('create-hmap') is logically @('(empty)').")
   (xdoc::desc
    "@('(hmap-fix hmap)')"
    (xdoc::p
     "Logically @('(fix hmap)'); in execution, the identity.
      Unlike @(tsee fix), this takes and returns the stobj.
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-in key hmap)')"
    (xdoc::p
     "Logically @('(in key hmap)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-lookup key hmap :default default)')"
    (xdoc::p
     "Logically @('(lookup key hmap :default default)').
      This is a macro for @('(hmap-lookup-fn key hmap default)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-lookup? key hmap)')"
    (xdoc::p
     "Logically @('(lookup? key hmap)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-update key val hmap)')"
    (xdoc::p
     "Logically @('(update key val hmap)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-delete key hmap)')"
    (xdoc::p
     "Logically @('(delete key hmap)').
      Time: expected @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-size hmap)')"
    (xdoc::p
     "Logically @('(size hmap)').
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-emptyp hmap)')"
    (xdoc::p
     "Logically @('(emptyp hmap)').
      Time: @($O(1)$)."))
   (xdoc::desc
    "@('(hmap-clear hmap)')"
    (xdoc::p
     "Logically @('(empty)').
      The table keeps its capacity."))
   (xdoc::desc
    "@('(hmap-update* map hmap)')"
    (xdoc::p
     "Update @('hmap') with each entry of the ordinary tmap @('map').
      Where both have a key, the value in @('map') replaces the old one.
      Logically @('(update* map hmap)').
      Time: expected @($O(n)$), where @($n$) is the size of @('map')."))
   (xdoc::desc
    "@('(hmap-keys hmap)')"
    (xdoc::p
     "Logically @('(keys hmap)'), a @(see tset::tset).
      Time: @($O(n \\log n)$)."))
   (xdoc::desc
    "@('(hmap-freeze hmap)')"
    (xdoc::p
     "Return the contents as an ordinary tmap object, rather than a stobj.
      Logically @('(fix hmap)').
      Time: @($O(n \\log n)$)."))
   (xdoc::desc
    "@('(hmap-thaw map hmap)')"
    (xdoc::p
     "Replace the contents with those of the ordinary tmap @('map').
      Logically @('(fix map)').
      Time: expected @($O(n)$), where @($n$) is the size of @('map'),
      plus the time to clear the previous contents."))))

;;;;;;;;;;;;;;;;;;;;

;; The foundation: a hash table from the map's keys to their values.
(defstobj hmap$c
  (hmap-ht$c :type (hash-table equal))
  :inline t)

(define hmap-lookup$c (key hmap$c default)
  (mv-let (val boundp)
      (hmap-ht$c-get? key hmap$c)
    (if boundp val default)))

(define hmap-lookup?$c (key hmap$c)
  (mv-let (val boundp)
      (hmap-ht$c-get? key hmap$c)
    (mv boundp val)))

(define hmap-emptyp$c (hmap$c)
  (equal (hmap-ht$c-count hmap$c) 0))

(define hmap-keys$c (hmap$c)
  (tset::from-oset (hmap-ht$c-keys hmap$c)))

;; Pair each key with its value in the table.
(define hmap-omap$c ((keys true-listp) hmap$c)
  (if (acl2::endp keys)
      nil
    (cons (cons (first keys)
                (hmap-ht$c-get (first keys) hmap$c))
          (hmap-omap$c (rest keys) hmap$c))))

(local
 (defrule assoc-equal-of-hmap-omap$c
   (equal (assoc-equal key (hmap-omap$c keys hmap$c))
          (and (member-equal key keys)
               (cons key (hmap-ht$c-get key hmap$c))))
   :induct t
   :enable hmap-omap$c))

(local
 (defrule omapp-of-hmap-omap$c
   (implies (set::setp keys)
            (omap::mapp (hmap-omap$c keys hmap$c)))
   :induct t
   :enable (hmap-omap$c
            set::setp
            data::omapp-of-cons)))

(define hmap-freeze$c (hmap$c)
  (from-omap (hmap-omap$c (hmap-ht$c-keys hmap$c) hmap$c)))

(local
 (defrule hmap-freeze$c-becomes-from-alist
   (implies (alistp (nth 0 hmap$c))
            (equal (hmap-freeze$c hmap$c)
                   (from-alist (nth 0 hmap$c))))
   :enable (hmap-freeze$c
            extensionality
            data::alist-keys-becomes-strip-cars
            data::hons-assoc-equal-becomes-assoc-equal
            data::omap-assoc-becomes-assoc-equal
            acl2::member-equal-of-strip-cars-iff-assoc-equal)))

(define hmap-clear$a ((map mapp))
  (declare (ignore map))
  (empty))

;; Logically, the table is an alist in which the first pair for a key shadows
;; any later ones, as in from-alist.
(defund-nx hmap$corr (hmap$c map)
  (and (alistp (nth 0 hmap$c))
       (equal map (from-alist (nth 0 hmap$c)))))

;;;;;;;;;;;;;;;;;;;;

(encapsulate ()
  (local
   (in-theory
    (enable hmap-lookup$c
            hmap-lookup?$c
            hmap-emptyp$c
            hmap-keys$c
            hmap-clear$a
            hmap$corr
            (:e empty)
            tset::equal-of-cardinality-and-0-becomes-emptyp
            tset::count-keys-becomes-cardinality-of-from-list-of-strip-cars
            data::alist-keys-becomes-strip-cars
            data::hons-assoc-equal-becomes-assoc-equal
            data::hons-remove-assoc-becomes-remove-assoc-equal
            acl2::member-equal-of-strip-cars-iff-assoc-equal)))

  (stobjs::defabsstobj-events hmap
    :foundation hmap$c
    :recognizer (hmapp :logic mapp :exec hmap$cp)
    :creator (create-hmap :logic empty$inline :exec create-hmap$c)
    :corr-fn hmap$corr
    :exports
    ((hmap-in :logic in$inline :exec hmap-ht$c-boundp)
     (hmap-lookup-fn :logic lookup$inline :exec hmap-lookup$c)
     (hmap-lookup? :logic lookup?$inline :exec hmap-lookup?$c)
     (hmap-update :logic update$inline :exec hmap-ht$c-put)
     (hmap-delete :logic delete$inline :exec hmap-ht$c-rem)
     (hmap-size :logic size$inline :exec hmap-ht$c-count)
     (hmap-emptyp :logic emptyp$inline :exec hmap-emptyp$c)
     (hmap-clear :logic hmap-clear$a :exec hmap-ht$c-clear)
     (hmap-keys :logic keys :exec hmap-keys$c)
     (hmap-freeze :logic fix$inline :exec hmap-freeze$c))))

(defmacro hmap-lookup (key hmap &key (default 'nil))
  `(hmap-lookup-fn ,key ,hmap ,default))

;;;;;;;;;;;;;;;;;;;;

(define hmap-fix (hmap)
  :returns hmap
  (mbe :logic (non-exec (fix hmap))
       :exec hmap)
  :inline t
  :enabled t)

;;;;;;;;;;;;;;;;;;;;

(define hmap-update*-loop ((omap omap::mapp) hmap)
  :returns hmap
  (if (omap::emptyp omap)
      (hmap-fix hmap)
    (mv-let (key val)
        (omap::head omap)
      (let ((hmap (hmap-update key val hmap)))
        (hmap-update*-loop (omap::tail omap) hmap)))))

(local
 (defrule hmap-update*-loop-becomes-update-from-omap
   (equal (hmap-update*-loop omap hmap)
          (update-from-omap omap hmap))
   :induct t
   :enable (hmap-update*-loop
            update-from-omap)))

(define hmap-update* ((map mapp) hmap)
  :returns hmap
  (mbe :logic (non-exec (update* map hmap))
       :exec (hmap-update*-loop (to-omap map) hmap))
  :enabled t)

(define hmap-thaw ((map mapp) hmap)
  :returns hmap
  (mbe :logic (non-exec (fix map))
       :exec (let ((hmap (hmap-clear hmap)))
               (hmap-update* map hmap)))
  :enabled t
  :guard-hints (("Goal" :in-theory (enable hmap-clear$a))))
