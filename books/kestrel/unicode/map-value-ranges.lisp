; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "ranges")
(include-book "range-operations")

(include-book "kestrel/data/tmap/keys" :dir :system)
(include-book "kestrel/data/tmap/lookup" :dir :system)
(include-book "kestrel/data/tmap/rlookup" :dir :system)
(include-book "kestrel/data/tset/to-oset" :dir :system)

(local (include-book "kestrel/data/tset/in" :dir :system))
(local (include-book "std/osets/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ ranges-of-map-values
  :parents (maps ranges)
  :short "The code points to which a map gives a value,
          as a list of ranges."
  :long
  (xdoc::topstring
   (xdoc::p
    "Some properties are represented as @(see maps)
     from the code points that have a value of their own
     to that value; every other code point has a default value.
     A regular expression can have a class
     for the code points that have a given value of such a property
     (see @(see property-classes)),
     and a class is a list of ranges.
     Here we get those ranges from the map:
     @(tsee map-key-list) is the code points that are in a map,
     and @(tsee map-value-ranges) is the ranges
     of the code points that have a given value, default or not.")
   (xdoc::p
    "These functions are for any map of the library
     whose keys are code points.
     They are notions of this library."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define code-points-to-ranges ((cps true-listp))
  :returns (ranges range-listp)
  :short "The ranges, of one code point each,
          of the code points of a list."
  :long
  (xdoc::topstring
   (xdoc::p
    "An element of the list that is not a code point is left out.
     The result need not be in normal form:
     see @(tsee ranges-normalize)."))
  (cond ((endp cps) nil)
        ((code-point-p (car cps))
         (cons (range (car cps) (car cps))
               (code-points-to-ranges (cdr cps))))
        (t (code-points-to-ranges (cdr cps))))
  :hooks nil

  ///

  (defrule code-point-in-ranges-p-of-code-points-to-ranges
    (equal (code-point-in-ranges-p cp (code-points-to-ranges cps))
           (if (member-equal (code-point-fix cp) cps) t nil))
    :induct t
    :enable (code-point-in-ranges-p
             code-point-in-range-p
             member-equal)))

;;;;;;;;;;;;;;;;;;;;

(defrulel member-equal-of-to-oset
  (iff (member-equal tset::x (tset::to-oset tset::set))
       (tset::in tset::x tset::set))
  :disable tset::oset-in-of-to-oset
  :use tset::oset-in-of-to-oset
  :enable set::in-to-member)

;;;;;;;;;;;;;;;;;;;;

(define map-key-list ((map tmap::mapp))
  :returns (keys true-listp :rule-classes :type-prescription)
  :short "The keys of a map, as a list without duplicates."
  :long
  (xdoc::topstring
   (xdoc::p
    "The keys are in the order of the map,
     which is the increasing order for code points."))
  (tset::to-oset (tmap::keys map))
  :hooks nil

  ///

  (defrule member-equal-of-map-key-list
    (iff (member-equal key (map-key-list map))
         (tset::in key (tmap::keys map)))))

;;;;;;;;;;;;;;;;;;;;

(define map-value-ranges (value default (map tmap::mapp))
  :returns (ranges range-listp)
  :short "The ranges of the code points to which a map,
          with a default for the code points that are not in it,
          gives a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the keys of the map that have the value.
     If the value is the default,
     they are also the code points that are not keys.
     The result is in normal form.
     It is computed from the whole map at each call."))
  (b* ((with-value (code-points-to-ranges
                    (tset::to-oset (tmap::rlookup value map)))))
    (if (equal value default)
        (ranges-union with-value
                      (ranges-complement
                       (code-points-to-ranges (map-key-list map))))
      (ranges-normalize with-value)))
  :hooks nil

  ///

  (defret ranges-normalized-p-of-map-value-ranges
    (ranges-normalized-p ranges))

  (defrule code-point-in-ranges-p-of-map-value-ranges
    (equal (code-point-in-ranges-p cp (map-value-ranges value default map))
           (b* (((mv in? val) (tmap::lookup? (code-point-fix cp) map)))
             (equal (if in? val default) value)))))
