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
     also written @(tsee full).
     The interval @($[x, x]$), which contains only @($x$),
     is also written @('(exact x)') (see @(tsee exact)).")
   (xdoc::p
    "Each interval has exactly one representation.
     In particular, there is exactly one empty interval.")
   (xdoc::p
    "Whether an interval contains a rational is checked by @(tsee inp).
     Two intervals that contain the same rationals are equal
     (see @(tsee extensionality)),
     and every nonempty interval contains a rational
     (see @(tsee arbitrary)).")
   (xdoc::p
    "Intervals form a bounded lattice under @(tsee subintervalp).
     The meet is @(tsee intersect) and the join is @(tsee hull).
     The least element is @('(empty)')
     and the greatest is @(tsee full).")
   (xdoc::p
    "Intervals support @(see arithmetic).")
   (xdoc::p
    "An interval may also stand for a range of integers
     (see @(see integral-intervals)).")))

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
     then the sum of @('a') and @('b') is in @('(+ x y)').
     The reciprocal and division are sound
     for nonzero divisors only (see @(tsee /)).")
   (xdoc::p
    "Addition, negation, subtraction and multiplication are also precise:
     every rational in the resulting interval
     is the result of the rational operation
     on some rationals in the interval arguments.
     For instance, every rational in @('(+ x y)')
     is the sum of a rational in @('x') and a rational in @('y')
     (see @(tsee +-witness)),
     and likewise for @('(* x y)')
     (see @(tsee *-witness-left) and @(tsee *-witness-right)).
     The reciprocal and division are precise
     when the interval of divisors
     contains no two rationals of opposite signs.")
   (xdoc::p
    "The rounding operations @(tsee floor), @(tsee ceiling)
     and @(tsee truncate) are sound in the same way.
     Their results are integral (see @(see integral-intervals)).
     Division of integers has its own operations,
     @(tsee ifloor) and @(tsee itruncate)
     (see @(see integral-intervals)).")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc integral-intervals
  :parents (intervals)
  :short "Intervals that stand for ranges of integers."
  :long
  (xdoc::topstring
   (xdoc::p
    "Every interval is a range of rationals;
     there is no separate type of intervals over the integers.
     A range of integers is instead represented by an integral interval
     (see @(tsee integralp)):
     one that is empty,
     or whose bounds are each infinite or closed with an integer value.
     For instance, the integers from 1 to 5
     are represented by @($[1, 5]$).")
   (xdoc::p
    "An integral interval still contains rationals that are not integers:
     @($[1, 5]$) contains @($3/2$).
     Whether an interval stands for a range of integers
     is not recorded in the interval.
     It is up to the client to keep track of this,
     and to consider only the integers that such an interval contains.")
   (xdoc::p
    "Any interval may be tightened to an integral one
     (see @(tsee tighten)).
     This is the greatest integral interval that it contains,
     and it contains the same integers.
     For instance, @($(0, 11/2]$) tightens to @($[1, 5]$).
     Two intervals with the same tightening
     are equivalent as ranges of integers (see @(tsee integral-equiv)).
     One interval contains every integer of another
     exactly when it contains the other's tightening.
     To prove this by considering an arbitrary integer,
     see @(tsee isubintervalp-sk).")
   (xdoc::p
    "The integral intervals are closed under
     @(tsee intersect), @(tsee hull),
     and the addition, negation, subtraction and multiplication
     of @(see arithmetic).
     Addition remains precise:
     every integer in a sum of integral intervals
     is the sum of an integer from each (see @(tsee i+-witness)).")
   (xdoc::p
    "Multiplication does not:
     the product of @($[2, 3]$) with itself is @($[4, 9]$),
     which contains @('5'),
     and @('5') is not the product of two integers between 2 and 3.
     Every rational in a product of integral intervals
     does lie between two products of an integer from each
     (see @(tsee i*-below-witness-left)
     and @(tsee i*-above-witness-left)),
     so no smaller interval contains all such products.")
   (xdoc::p
    "The rounding operations @(tsee floor), @(tsee ceiling)
     and @(tsee truncate)
     take any interval to an integral one.
     For instance, the floor of @($(1/2, 3)$) is @($[0, 2]$).
     They are precise over the integers:
     every integer in the floor of an interval
     is the floor of some rational in the interval
     (see @(tsee floor-witness)),
     and likewise for the ceiling (see @(tsee ceiling-witness))
     and the truncation (see @(tsee truncate-witness)).")
   (xdoc::p
    "Division of integers has its own operations,
     @(tsee ifloor) and @(tsee itruncate),
     since the quotient of two integers need not be an integer.
     They contain the quotient, rounded down or toward @('0'),
     of every integer in the first interval
     by every nonzero integer in the second.
     For instance, @('ifloor') of @($[1, 10]$) by @($[-1, 2]$)
     is @($[-10, 10]$).
     Like multiplication, they are not precise:
     @('ifloor') of @($[10, 10]$) by @($[1, 2]$) is @($[5, 10]$),
     and only @('5') and @('10') are such quotients.
     Every integer in the result does lie between two of the quotients
     (see @(tsee ifloor-below-witness-left)
     and @(tsee ifloor-above-witness-left),
     and likewise for @('itruncate')),
     so no smaller interval contains them all.")))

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
     when some rational satisfies both (see @(tsee consistentp)).")
   (xdoc::p
    "A bound is integral when it is infinite,
     or closed with an integer value (see @(tsee bound-integralp)).
     These are the bounds of @(see integral-intervals).")))
