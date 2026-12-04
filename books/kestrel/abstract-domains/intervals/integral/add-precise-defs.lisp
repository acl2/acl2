; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "../type-defs")
(include-book "../exact-defs")
(include-book "../inp-defs")
(include-book "../intersect-defs")
(include-book "../add-defs")
(include-book "../negate-defs")
(include-book "type-defs")
(include-book "iarbitrary-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "add-precise"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (i+-witness
          ))
