; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "../bounds/type-defs")
(include-book "../type-defs")
(include-book "../interval-defs")
(include-book "../inp-defs")
(include-book "../intersect-defs")
(include-book "../hull-defs")
(include-book "../multiply-defs")
(include-book "../reciprocal-defs")
(include-book "../divide-defs")
(include-book "type-defs")
(include-book "iarbitrary-defs")
(include-book "floor-defs")
(include-book "truncate-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "divide"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (i/-below-witness-left
          i/-below-witness-right
          i/-above-witness-left
          i/-above-witness-right
          ifloor
          ifloor-below-witness-left
          ifloor-below-witness-right
          ifloor-above-witness-left
          ifloor-above-witness-right
          itruncate
          itruncate-below-witness-left
          itruncate-below-witness-right
          itruncate-above-witness-left
          itruncate-above-witness-right
          ))
