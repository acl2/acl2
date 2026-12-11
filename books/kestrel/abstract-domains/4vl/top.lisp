; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "defs")
(include-book "value")
(include-book "may-must")
(include-book "not")
(include-book "and")
(include-book "or")
(include-book "xor")
(include-book "implies")
(include-book "iff")
(include-book "truth-order")
(include-book "refines")
(include-book "join")
(include-book "meet")
(include-book "strict")
(include-book "lazy")
(include-book "fty")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book includes every 4vl book, to certify them together and to check
;; for name collisions. Users should include only the books they need: the
;; "-defs" books non-locally, and the matching rules books locally.
