; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bounds/type-defs")
(include-book "bounds/order-defs")
(include-book "type-defs")
(include-book "interval-defs")
(include-book "inp-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "subintervalp"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (subintervalp
          ))

;; The quantified function is restated in full, with its guard verification,
;; since defredundant does not reproduce the latter.

(defun-sk subintervalp-sk (x y)
  (declare (xargs :verify-guards nil))
  (declare (xargs :guard t))
  (forall (r)
          (non-exec (implies (inp r x) (inp r y))))
  :rewrite
  (implies (subintervalp-sk x y)
           (non-exec (implies (inp r x) (inp r y))))
  :skolem-name subintervalp-sk-witness
  :thm-name subintervalp-sk-necc)

(verify-guards subintervalp-sk)
