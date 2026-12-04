; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "std/util/defrule" :dir :system)

(include-book "../type-defs")
(include-book "../add-defs")
(include-book "type-defs")

(local (include-book "std/basic/controlled-configuration" :dir :system))
(local (acl2::controlled-configuration :hooks nil :type-prescription :none))

(local (include-book "../bounds/type"))
(local (include-book "../bounds/add"))
(local (include-book "../bounds/integral"))
(local (include-book "../type"))
(local (include-book "../interval"))
(local (include-book "../add"))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defrule integralp-of-+
  (implies (and (integralp x)
                (integralp y))
           (integralp (+ x y)))
  :enable integralp)
