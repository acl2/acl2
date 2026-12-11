; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "3VL")

(include-book "tools/rulesets" :dir :system)

(include-book "kestrel/abstract-domains/4vl/value-defs" :dir :system)

(local (include-book "std/util/defredundant" :dir :system))
(local (include-book "value"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(std::defredundant
  :names (p
          fix
          equiv
          ))

(defequiv equiv)

;; These rules must be non-local: other books export type-prescription rules
;; concluding (p ...), which require p to be a compound recognizer, which in
;; turn requires it to be known Boolean.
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

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Each 3vl operator is defined as the corresponding 4vl operator applied to
;; fixed arguments. The to-4vl ruleset holds those definitions; the from-4vl
;; ruleset holds the rules that rewrite 4vl operators applied to 3vl values
;; into the 3vl operators. The two loop, so enable at most one of them.

(def-ruleset to-4vl nil)

(def-ruleset from-4vl nil)
