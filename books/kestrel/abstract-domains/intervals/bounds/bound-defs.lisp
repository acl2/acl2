; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "kestrel/utilities/arith-fix-and-equiv-defs" :dir :system)

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "bound"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (boundp
          bound-fix
          bound-equiv
          closed
          open
          bound-finitep
          bound-closedp
          bound-value
          ))

(defequiv bound-equiv)

;; These rules must be non-local: other books export type-prescription rules
;; concluding (boundp ...), which require boundp to be a compound recognizer,
;; which in turn requires it to be known Boolean.
(defthm boundp-type-prescription
  (booleanp (boundp x))
  :rule-classes ((:type-prescription :typed-term (boundp x)))
  :hints (("Goal" :in-theory (enable boundp))))

(defthm boundp-compound-recognizer
  (implies (boundp x)
           (or (equal x nil)
               (rationalp x)
               (consp x)))
  :rule-classes :compound-recognizer
  :hints (("Goal" :in-theory (enable boundp))))
