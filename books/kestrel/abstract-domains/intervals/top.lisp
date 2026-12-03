; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "noninterval-arith-support")
(include-book "bounds/top")
(include-book "core")
(include-book "inp")
(include-book "subintervalp")
(include-book "arithmetic")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; See also other interval arithmetic theories:
;; - nonstd/nsa/intervals
;; - workshops/2004/gameiro-manolios/support/interval
;; - centaur/vl2014/mlib/interval
;; - tau/bounders/elementary-bounders
