; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(include-book "value-defs")
(include-book "may-must-defs")
(include-book "not-defs")
(include-book "and-defs")
(include-book "or-defs")
(include-book "xor-defs")
(include-book "implies-defs")
(include-book "iff-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "strict"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (binary-strict-and$inline
          strict-and
          binary-strict-or$inline
          strict-or
          binary-strict-xor$inline
          strict-xor
          strict-implies
          binary-strict-iff$inline
          strict-iff
          ))

(add-macro-fn strict-and binary-strict-and$inline t)
(add-macro-fn strict-or binary-strict-or$inline t)
(add-macro-fn strict-xor binary-strict-xor$inline t)
(add-macro-fn strict-iff binary-strict-iff$inline t)
