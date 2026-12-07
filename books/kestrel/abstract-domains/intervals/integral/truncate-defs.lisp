; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "../bounds/type-defs")
(include-book "../bounds/order-defs")
(include-book "../bounds/tighten-defs")
(include-book "../bounds/round-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../inp-defs")
(include-book "../intersect-defs")
(include-book "../hull-defs")
(include-book "../negate-defs")
(include-book "../multiply-defs")
(include-book "floor-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "truncate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (truncate
          truncate-witness
          ))
