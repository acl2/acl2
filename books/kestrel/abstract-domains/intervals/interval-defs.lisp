; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "INTERVAL")

(include-book "bounds/bound-defs")
(include-book "bounds/consistent-defs")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "interval"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (intervalp
          empty
          interval
          full
          fix
          equiv
          emptyp
          interval$
          lower
          upper
          ))

(defequiv equiv)

;; These rules must be non-local: other books export type-prescription rules
;; concluding (intervalp ...), which require intervalp to be a compound
;; recognizer, which in turn requires it to be known Boolean.
(defthm intervalp-type-prescription
  (booleanp (intervalp x))
  :rule-classes ((:type-prescription :typed-term (intervalp x)))
  :hints (("Goal" :in-theory (enable intervalp))))

(defthm intervalp-compound-recognizer
  (if (intervalp x)
      (or (consp x)
          (equal x nil))
    (not (equal x nil)))
  :rule-classes :compound-recognizer
  :hints (("Goal" :in-theory (enable intervalp))))
