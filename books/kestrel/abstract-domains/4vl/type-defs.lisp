; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "4VL")

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "type"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (p
          fix
          equiv
          ))

(defequiv equiv)

(defthm p-type-prescription
  (booleanp (p x))
  :rule-classes ((:type-prescription :typed-term (p x)))
  :hints (("Goal" :in-theory (enable p))))

(defthm p-compound-recognizer
  (if (p x)
      (symbolp x)
    (acl2::and (acl2::not (equal x t))
               (acl2::not (equal x nil))))
  :rule-classes :compound-recognizer
  :hints (("Goal" :in-theory (enable p))))
