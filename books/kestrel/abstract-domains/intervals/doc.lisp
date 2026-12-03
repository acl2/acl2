; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "xdoc/constructors" :dir :system)

(include-book "top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book is used only for the manual. It is not intended to be included by
;; ordinary books.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc intervals
  :parents (acl2::abstract-domains)
  :short "Rational intervals."
  :long
  (xdoc::topstring
    (xdoc::p
      "An @(see interval) represents a range of possible rational values. If it
       is not empty, it is characterized by its optional minimum and its
       optional maximum (see @(tsee min) and @(tsee max)). These bounds are
       <i>inclusive</i>. That is, the minimum, if it exists, is included in the
       interval. The same applies to the maximum.")
    (xdoc::p
      "The empty interval, written @($\\emptyset$), is represented by
       @('(empty)'). A bounded interval @($[x, y]$) (for rationals @($x$) and
       @($y$)) is represented by @('(interval x y)'). An interval that is
       bounded below but not above, such as @($[x, \\infty)$), is represented
       by @('(interval x nil)'). Similarly, @($(-\\infty, y]$) corresponds to
       @('(interval nil y)'). We refer to the totally unbounded interval,
       (@($(-\\infty, \\infty)$), @('(interval nil nil)')) as @(see full).")
    (xdoc::p
      "Intervals form a bounded lattice under the @(tsee subintervalp) order.
       The join of the lattice is @(tsee hull), and the meet is
       @(tsee intersect). The bottom element is the @(tsee empty) interval, and
       the top is @(tsee full).")
    (xdoc::p
      "We define various arithmetic operations on intervals. Each arithmetic
       operation is the tightest interval extension of the regular arithmetic
       operation. (See @(see arithmetic) for a definition of ``tightest
       interval extension.'')")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc bounds
  :parents (intervals)
  :short "Bounds of @(see intervals)."
  :long
  (xdoc::topstring
   (xdoc::p
    "A bound is either infinite or finite.
     A finite bound has a rational value, and is either closed or open.
     A closed bound admits its value; an open bound does not.
     The infinite bound is @('nil').
     Finite bounds are constructed with @(tsee closed) and @(tsee open).")
   (xdoc::p
    "The same bounds serve as lower bounds and as upper bounds.
     A bound does not record which it is;
     that is determined by the operation applied to it.
     For instance, the infinite bound is the least lower bound
     under @(tsee lower<=),
     and the greatest upper bound under @(tsee upper<=).")
   (xdoc::p
    "A lower bound and an upper bound are consistent
     when some rational satisfies both (see @(tsee consistentp)).")))
