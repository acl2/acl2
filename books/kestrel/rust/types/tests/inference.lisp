; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../inference")

; Tests of the types of inference, their unification, and the fallback.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defconst *u8* (ity-integer (integer-type-u8)))

; A state with three variables: ?0 of an integer literal, ?1 general,
; and ?2 diverging.

(defconst *ist3*
  (b* ((ist (make-infer-state :vars nil :next 0))
       ((mv & ist) (fresh-var (var-kind-int) ist))
       ((mv & ist) (fresh-var (var-kind-general) ist))
       ((mv & ist) (fresh-var (var-kind-diverging) ist)))
    ist))

; Unifying two variables binds the first to the second;
; a binding of the second then reaches the first.

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-var 0) *ist3*))
      ((mv ok2 ist) (unify-types (ity-var 0) *u8* ist)))
   (and ok1
        ok2
        (equal (ity-resolve (ity-var 1) (infer-state->vars ist)) *u8*))))

; Variables on both sides of a tuple.

(assert-event
 (b* (((mv okp ist) (unify-types (ity-tuple (list (ity-var 0) (ity-bool)))
                                 (ity-tuple (list *u8* (ity-var 2)))
                                 *ist3*))
      (vars (infer-state->vars ist)))
   (and okp
        (equal (ity-resolve (ity-var 0) vars) *u8*)
        (equal (ity-resolve (ity-var 2) vars) (ity-bool)))))

; Failures, which leave the state as it was:
; a variable of an integer literal and bool,
; two integer types, tuples of different lengths,
; and a variable in the type that would replace it.

(defun unify-fails-p (a b ist)
  (b* (((mv okp new-ist) (unify-types a b ist)))
    (and (not okp)
         (equal new-ist ist))))

(assert-event (unify-fails-p (ity-var 0) (ity-bool) *ist3*))

(assert-event
 (unify-fails-p *u8* (ity-integer (integer-type-u16)) *ist3*))

(assert-event
 (unify-fails-p (ity-tuple (list (ity-var 1)))
                (ity-tuple (list (ity-bool) (ity-char)))
                *ist3*))

(assert-event
 (unify-fails-p (ity-var 1) (ity-tuple (list (ity-var 1))) *ist3*))

; The fallback: i32 for an integer literal;
; () or ! for a diverging expression;
; none for a general variable.

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-bool) *ist3*))
      ((mv ok2 ist) (infer-state-fallback
                     (never-fallback (version-1.87.0) (edition-2021))
                     ist))
      (vars (infer-state->vars ist)))
   (and ok1
        ok2
        (equal (ity-resolve (ity-var 0) vars)
               (ity-integer (integer-type-i32)))
        (equal (ity-resolve (ity-var 2) vars) (ity-tuple nil)))))

(assert-event
 (b* (((mv ok1 ist) (unify-types (ity-var 1) (ity-bool) *ist3*))
      ((mv ok2 ist) (infer-state-fallback
                     (never-fallback (version-1.100.0) (edition-2021))
                     ist)))
   (and ok1
        ok2
        (equal (ity-resolve (ity-var 2) (infer-state->vars ist))
               (ity-never)))))

(assert-event
 (b* (((mv okp &) (infer-state-fallback
                   (never-fallback (version-1.87.0) (edition-2024))
                   *ist3*)))
   (not okp)))
