; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "../interval-defs")
(include-book "../inp-defs")
(include-book "../multiply-defs")
(include-book "integral-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "multiply"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (i*-below-witness-left
          i*-below-witness-right
          i*-above-witness-left
          i*-above-witness-right
          ))
