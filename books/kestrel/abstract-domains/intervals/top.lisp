; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bounds/top")
(include-book "defs")
(include-book "type")
(include-book "interval")
(include-book "exact")
(include-book "inp")
(include-book "subintervalp")
(include-book "extensionality")
(include-book "intersect")
(include-book "hull")
(include-book "add")
(include-book "negate")
(include-book "add-precise")
(include-book "multiply")
(include-book "reciprocal")
(include-book "divide")
(include-book "fty")
(include-book "integral/top")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; This book includes every interval book, to certify them together and to
;; check for name collisions. Users should include only the books they need:
;; the "-defs" books non-locally, and the matching rules books locally.

;; See also other interval arithmetic theories:
;; - nonstd/nsa/intervals
;; - workshops/2004/gameiro-manolios/support/interval
;; - centaur/vl2014/mlib/interval
;; - tau/bounders/elementary-bounders
