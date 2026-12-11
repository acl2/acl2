; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "defs")
(include-book "bound")
(include-book "order")
(include-book "min-max")
(include-book "inp")
(include-book "consistent")
(include-book "complement")
(include-book "add")
(include-book "negate")
(include-book "multiply")
(include-book "reciprocal")
(include-book "integral")
(include-book "tighten")
(include-book "round")
(include-book "fty")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book includes every bounds book, to certify them together and to check
;; for name collisions. Users should include only the books they need: the
;; "-defs" books non-locally, and the matching rules books locally.
