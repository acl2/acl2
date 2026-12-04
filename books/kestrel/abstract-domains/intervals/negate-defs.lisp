; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bounds/type-defs")
(include-book "bounds/consistent-defs")
(include-book "bounds/add-defs")
(include-book "bounds/negate-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "add-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "negate"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (unary--
          -
          binary--
          ))

(add-macro-fn - unary--)
