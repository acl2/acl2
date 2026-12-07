; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bounds/type-defs")
(include-book "bounds/order-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/reciprocal-defs")
(include-book "type-defs")
(include-book "interval-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "reciprocal"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (unary-/
          /
          ))

(add-macro-fn / unary-/)
