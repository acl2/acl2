; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bound-defs")
(include-book "order-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "min-max"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (binary-lower-min$inline
          lower-min
          binary-lower-max$inline
          lower-max
          binary-upper-min$inline
          upper-min
          binary-upper-max$inline
          upper-max
          ))

(add-macro-fn lower-min binary-lower-min$inline t)
(add-macro-fn lower-max binary-lower-max$inline t)
(add-macro-fn upper-min binary-upper-min$inline t)
(add-macro-fn upper-max binary-upper-max$inline t)
