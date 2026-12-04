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
    "An @(see interval) represents a range of rational values.
     If it is not empty, it is characterized by
     a lower bound and an upper bound (see @(tsee lower) and @(tsee upper)).
     Each bound is either infinite, or finite and closed, or finite and open
     (see @(see bounds)).")
   (xdoc::p
    "The empty interval, written @($\\emptyset$), is @('(empty)').
     The interval @($[x, y)$), for rationals @($x$) and @($y$),
     is @('(interval (closed x) (open y))').
     An interval that is bounded below but not above,
     such as @($[x, \\infty)$), is @('(interval (closed x) nil)').
     The interval containing every rational,
     @($(-\\infty, \\infty)$), is @('(interval nil nil)'),
     also written @(tsee full).")
   (xdoc::p
    "Each interval has exactly one representation.
     In particular, there is exactly one empty interval.")
   (xdoc::p
    "Intervals form a bounded lattice under @(tsee subintervalp).
     The meet is @(tsee intersect) and the join is @(tsee hull).
     The least element is @('(empty)')
     and the greatest is @(tsee full).")
   (xdoc::p
    "Intervals support @(see arithmetic).")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc arithmetic
  :parents (intervals)
  :short "Arithmetic on @(see intervals)."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each arithmetic operation on intervals
     corresponds to an operation on rationals.
     The interval operation is sound:
     when each interval argument contains
     the corresponding rational argument,
     the resulting interval contains the rational result.
     For instance, if @('a') is in @('x') and @('b') is in @('y'),
     then the sum of @('a') and @('b') is in @('(+ x y)').")
   (xdoc::p
    "The operations here are also precise:
     every rational in the resulting interval
     is the result of the rational operation
     on some rationals in the interval arguments.
     For instance, every rational in @('(+ x y)')
     is the sum of a rational in @('x') and a rational in @('y')
     (see @(tsee +-witness)).")))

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
