; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "defs")
(include-book "integral")
(include-book "iarbitrary")
(include-book "intersect")
(include-book "hull")
(include-book "add")
(include-book "negate")
(include-book "multiply")
(include-book "floor")
(include-book "ceiling")
(include-book "truncate")
(include-book "divide")
(include-book "extensionality")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book includes every integral interval book, to certify them together
;; and to check for name collisions. Users should include only the books they
;; need: the "-defs" books non-locally, and the matching rules books locally.
