; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/defrule" :dir :system)

(include-book "../type-defs")
(include-book "../hull-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/min-max"))
(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../hull"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of-hull
  (implies (and (integralp x)
                (integralp y))
           (integralp (hull x y)))
  :enable (integralp
           lower-of-hull
           upper-of-hull))
