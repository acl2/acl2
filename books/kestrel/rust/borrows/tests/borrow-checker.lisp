; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../borrow-checker")
(include-book "../../evaluation/program-runs")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Each test is a program with the kind of the first error
; of borrow checking, or :ok if there is none.
; Whether there is one is as in rustc 1.87.0 and 1.100.0
; with Polonius (-Zpolonius=legacy).
; The essential rules give the same answer where nothing else is said.

; The result for a program, which must pass the steps before.

(defun program-result (program version edition rules)
  (declare (xargs :mode :program))
  (b* ((bytes (acl2::string=>nats program))
       (parsed (rust$::parse-bytes bytes edition version "test"))
       ((when (fty::reserrp parsed)) :syntax-error)
       (crate (rust$::parsed-unit->crate parsed))
       ((unless (endp (crate-outside-r0 crate))) :outside-r0)
       ((mv erp crate) (resolve-crate crate))
       ((when erp) :not-resolved)
       ((mv erp crate) (elaborate-crate crate version edition))
       ((when erp) :not-elaborated)
       ((mv erp typings) (check-crate crate))
       ((when erp) :not-typed)
       ((when (check-crate-patterns crate typings)) :patterns-not-valid)
       (errors (crate-borrow-errors (crate-adjust crate typings)
                                    (crate-adjusted-typings crate typings)
                                    version
                                    edition
                                    rules)))
    (if (endp errors)
        :ok
      (borrow-error-kind-kind (borrow-error->kind (car errors))))))

(defun program-results (program rules)
  (declare (xargs :mode :program))
  (list
   (program-result program (version-1.87.0) (edition-2021) rules)
   (program-result program (version-1.87.0) (edition-2024) rules)
   (program-result program (version-1.100.0) (edition-2021) rules)
   (program-result program (version-1.100.0) (edition-2024) rules)))

(defun same-result (result)
  (declare (xargs :mode :program))
  (list result result result result))

; With both sets of rules, in both versions and both editions.

(defmacro check (result program)
  `(progn
     (assert! (equal (program-results ,program (borrow-rules-polonius))
                     (same-result ,result)))
     (assert! (equal (program-results ,program (borrow-rules-essential))
                     (same-result ,result)))))

; With a result that is different for the two sets of rules.

(defmacro check-rules (polonius essential program)
  `(progn
     (assert! (equal (program-results ,program (borrow-rules-polonius))
                     (same-result ,polonius)))
     (assert! (equal (program-results ,program (borrow-rules-essential))
                     (same-result ,essential)))))

; With a result for each of 1.87.0 and 1.100.0, and each of 2021 and 2024.

(defmacro check-each (results program)
  `(assert! (equal (program-results ,program (borrow-rules-polonius))
                   ',results)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Conflicts with loans, and uses after them.

(check :ok "fn main() { let a = 1u8; let r = &a; let y = *r; }")

(check :lost
       "fn main() { let mut a = 1u8; let r = &a; a = 2; let y = *r; }")

(check :ok
       "fn main() { let mut a = 1u8; let r = &a; a = 2; }")

(check :lost
       "fn main() {
            let mut r = &1u8;
            { let x = 5u8; r = &x; }
            let y = *r;
        }")

(check :ok
       "fn main() {
            let mut a = 1u8; let b = 2u8; let mut r = &a;
            a = 2; r = &b; let y = *r;
        }")

(check :lost
       "fn main() { let mut a = 1u8; let r = &mut a; let y = a; *r = 2; }")

(check :ok
       "fn main() {
            let mut t = (1u8, 2u8);
            let r = &mut t.0; let s = &mut t.1; *r = 3; *s = 4;
        }")

(check :lost
       "fn main() {
            let mut t = [1u8, 2u8];
            let r = &mut t[0]; let s = &mut t[1]; *r = 3; *s = 4;
        }")

(check :lost
       "enum E { A(u8), B }
        fn main() {
            let mut e = E::A(1);
            let p = match e { E::A(ref mut f) => f, E::B => return };
            e = E::B; let y = *p;
        }")

; Reborrows.

(check :ok
       "fn main() {
            let mut a = 1u8; let r = &mut a;
            let s = &mut *r; *s = 2; *r = 3;
        }")

(check :lost
       "fn main() {
            let mut a = 1u8; let r = &mut a;
            let s = &mut *r; *r = 3; *s = 2;
        }")

(check :lost
       "fn main() {
            let mut a = 1u8; let r = &mut a;
            let s = &*r; a = 2; let y = *s;
        }")

;;;;;;;;;;;;;;;;;;;;

; What the two sets of rules take to be possible.

; A copy of p gets what p gets later through pp, in Polonius.

(check-rules :lost
             :ok
             "fn main() {
                  let a = 1u8; let mut b = 2u8;
                  let mut p = &a; let pp = &mut p;
                  let q = *pp; *pp = &b;
                  b = 3; let y = *q;
              }")

; What two branches give together, if q is used after them.

(check-rules :lost
             :ok
             "fn f(c: bool) {
                  let a = 1u8; let mut b = 2u8;
                  let mut q = &a; let mut r = &a;
                  if c { q = &b; } else { r = q; }
                  let x = *q; b = 3; let y = *r;
              }
              fn main() {}")

(check :ok
       "fn f(c: bool) {
            let a = 1u8; let mut b = 2u8;
            let mut q = &a; let mut r = &a;
            if c { q = &b; } else { r = q; }
            b = 3; let y = *r;
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let a = 1u8; let mut b = 2u8;
            let mut q = &a; let mut r = &a;
            if c { q = &b; } else { r = q; }
            q = &a; let x = *q; b = 3; let y = *r;
        }
        fn main() {}")

; A type that the program writes lets the inner references
; flow into the outer ones, in Polonius.

(check-rules :lost
             :ok
             "fn main() {
                  let mut a = 1u8; let p = (&a, 5u8);
                  let rr: &(&u8, u8) = &p; let q: &u8 = &(*rr).1;
                  a = 2; let z = *q;
              }")

(check :ok
       "fn main() {
            let mut a = 1u8; let p = (&a, 5u8);
            let rr = &p; let q = &(*rr).1;
            a = 2; let z = *q;
        }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Moves, and what can be changed.

(check :moved
       "struct T(u8);
        fn main() { let t = T(1); let u = t; let v = t; }")

(check :ok
       "struct T(u8);
        fn main() { let mut t = T(1); let u = t; t = T(2); let v = t; }")

(check :moved
       "struct T(u8);
        fn f(c: bool) { let t = T(1); while c { let u = t; } }
        fn main() {}")

(check :moved
       "fn main() {
            let mut a = 1u8; let r = &mut a;
            let s = r; *r = 2;
        }")

(check :moved-out
       "struct T(u8);
        fn main() { let t = T(1); let r = &t; let u = *r; }")

(check :moved-out
       "struct T(u8);
        fn main() { let t = [T(1), T(2)]; let u = t[0]; }")

(check :immutable "fn main() { let a = 1u8; a = 2; }")

(check :immutable "fn main() { let a = 1u8; let r = &mut a; }")

(check :immutable "fn main() { let a = 1u8; a += 1; }")

(check :shared
       "fn main() { let mut a = 1u8; let r = &a; *r = 2; }")

(check :shared
       "fn main() {
            let mut a = 1u8; let mut r = &mut a;
            let s = &r; **s = 2;
        }")

(check :ok
       "fn main() { let mut a = 1u8; let r = &mut a; *r = 2; }")

; A struct expression with a base takes only the fields that are not given.

(check :ok
       "struct S { a: T, b: T, c: u8 } struct T(u8);
        fn main() {
            let s = S { a: T(1), b: T(2), c: 3 };
            let t = S { a: T(4), ..s }; let u = s.a;
        }")

(check :moved
       "struct S { a: T, b: T, c: u8 } struct T(u8);
        fn main() {
            let s = S { a: T(1), b: T(2), c: 3 };
            let t = S { a: T(4), ..s }; let u = s.b;
        }")

; An array [t; n] takes t whatever n is.

(check :moved
       "struct T(u8);
        fn main() { let t = T(1); let a = [t; 0]; let u = t; }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Uses of values.

(check :ok "fn main() { { let z = 1u8; &z }; }")

(check :ok "fn main() { ({ let z = 1u8; &z }); }")

(check :ok
       "fn f(c: bool) { if c { let z = 1u8; &z } else { &2u8 }; }
        fn main() {}")

(check :ok "fn main() { loop { let z = 1u8; break &z; }; }")

(check :lost "fn main() { let x = { let z = 1u8; &z }; }")

(check :lost "fn main() { let _ = { let z = 1u8; &z }; }")

(check :lost "fn main() { let x = loop { let z = 1u8; break &z; }; }")

(check :lost "fn main() { ({ let z = 1u8; &z }, 1u8); }")

(check :lost "fn main() { [{ let z = 1u8; &z }; 2]; }")

(check :lost "fn main() { ({ let z = 1u8; &z }) as &u8; }")

(check :lost
       "fn main() { let mut a = 1u8; let r = &a; a = 2; let _ = r; }")

(check :ok
       "struct T(u8);
        fn main() { let t = T(1); let u = t; let _ = t; }")

; Operands that wait for others.

(check :lost
       "fn main() { let mut a = 1u8; let t = (&a, { a = 2; 3u8 }); }")

(check :ok
       "fn main() {
            let mut a = 1u8; let b = 2u8; let mut r = &a;
            r = { a = 2; &b }; let y = *r;
        }")

; An index is evaluated before the array is used.

(check :moved
       "struct T(u8);
        fn main() {
            let a = [T(1)];
            let r = &a[{ let b = a; 0usize }];
        }")

; A compound assignment evaluates its right side first.

(check :ok
       "fn main() {
            let mut a = 1u8; let r = &mut a;
            a += { *r = 2; 1 };
        }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Conditions.

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            if c && { r = &b; true } { let y = *r; }
        }
        fn main() {}")

(check :lost
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            if c && { r = &b; true } { } else { let y = *r; }
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            if c || { r = &b; true } { } else { let y = *r; }
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            if (!((c && { r = &b; true }))) { } else { let y = *r; }
        }
        fn main() {}")

; A block hides the two ways.

(check :lost
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            if { c && { r = &b; true } } { let y = *r; }
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut r = &a; a = 2;
            while c && { r = &b; true } { let y = *r; }
        }
        fn main() {}")

; What control does not reach is not checked.

(check :ok
       "fn main() {
            let mut a = 1u8; let r = &a; a = 2; return; let y = *r;
        }")

(check :ok
       "fn main() {
            let mut a = 1u8; let r = &a; a = 2; loop {} let y = *r;
        }")

(check :lost
       "fn main() {
            let mut a = 1u8; let r = &a; a = 2; while true {} let y = *r;
        }")

(check :lost
       "fn main() {
            let mut a = 1u8; let r = &a; a = 2;
            if let x = 1u8 { return; } let y = *r;
        }")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Loops.

(check :lost
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut p = &b;
            while c { let y = *p; p = &a; a = 2; }
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut p = &b;
            while c { p = &a; let y = *p; a = 2; }
        }
        fn main() {}")

; It takes three times through this loop until r has the loan of a.

(check :lost
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8;
            let mut p = &b; let mut q = &b; let mut r = &b;
            while c { r = q; q = p; p = &a; }
            a = 2; let y = *r;
        }
        fn main() {}")

(check :ok
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut p = &a;
            a = 2;
            loop { if c { p = &b; break; } }
            let y = *p;
        }
        fn main() {}")

(check :lost
       "fn f(c: bool, d: bool) {
            let mut a = 1u8; let b = 2u8; let mut p = &b;
            while c { let y = *p; p = &a; if d { continue; } p = &b; a = 2; }
            a = 3; let z = *p;
        }
        fn main() {}")

(check :lost
       "fn f(c: bool) {
            let mut a = 1u8; let b = 2u8; let mut p = &b;
            'a: loop {
                loop { if c { p = &a; continue 'a; } break; }
                let y = *p; a = 2;
            }
        }
        fn main() {}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Calls and functions.

; The implicit reborrow of an argument starts with the call.

(check :ok
       "fn g(r: &mut u8, n: u8) {}
        fn main() { let mut a = 1u8; let r = &mut a; g(r, *r); }")

(check :lost
       "fn g(r: &mut u8, s: &u8) {}
        fn main() { let mut a = 1u8; g(&mut a, &a); }")

(check :lost
       "fn g(r: &mut u8, s: &mut u8) {}
        fn main() { let mut a = 1u8; g(&mut a, &mut a); }")

; The references in the result come from that in the arguments.

(check :lost
       "fn g(r: &u8) -> &u8 { r }
        fn main() { let mut a = 1u8; let p = g(&a); a = 2; let y = *p; }")

(check :ok
       "fn g(r: &u8, n: u8) -> u8 { n }
        fn main() { let mut a = 1u8; let p = g(&a, 2); a = 3; let y = p; }")

; A call whose result has a type without values does not return.

(check :ok
       "enum V {}
        fn g() -> V { loop {} }
        fn f() { let mut a = 1u8; let r = &a; a = 2; g(); let y = *r; }
        fn main() {}")

(check :lost
       "enum V {}
        fn f(v: V) { let mut a = 1u8; let r = &a; a = 2; v; let y = *r; }
        fn main() {}")

; What goes to the caller.

(check :ok "fn f(x: &u8) -> &u8 { x } fn main() {}")

(check :ok "fn f(x: &u8) -> &u8 { &1u8 } fn main() {}")

(check :caller "fn f(x: &u8) -> &u8 { let a = 1u8; &a } fn main() {}")

(check :caller
       "fn f(x: &u8) -> &u8 { let a = 1u8; return &a; loop {} }
        fn main() {}")

(check :lost
       "fn f(x: &mut u8) -> &mut u8 { let p = &mut *x; *x = 1; p }
        fn main() {}")

(check :caller
       "fn f(mut x: &u8) { let b = 1u8; x = &b; let y = *x; }
        fn main() {}")

(check :caller
       "fn f((mut x): &u8) { let b = 1u8; x = &b; let y = *x; }
        fn main() {}")

(check :ok
       "fn f(mut x @ _: &u8) { let b = 1u8; x = &b; let y = *x; }
        fn main() {}")

(check :ok
       "fn f((mut x, _): (&u8, u8)) { let b = 1u8; x = &b; let y = *x; }
        fn main() {}")

(check :caller
       "fn f(x: &mut &u8, y: &u8) { *x = y; }
        fn main() {}")

(check :ok
       "fn f((x, _): (&u8, u8)) -> &u8 { x }
        fn main() {}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Patterns.

(check :ok
       "fn main() {
            let mut s = (1u8, 2u8); let r = &mut s.0;
            match s { (_, 2) => {} _ => {} } *r = 1;
        }")

(check :lost
       "fn main() {
            let mut s = (1u8, 2u8); let r = &mut s.0;
            match s { (1, _) => {} _ => {} } *r = 1;
        }")

; An arm after _ is tried too.

(check :lost
       "fn main() {
            let mut s = 1u8; let r = &mut s;
            match s { _ => {} 1 => {} } *r = 1;
        }")

; A range with all the values is not tested.

(check :ok
       "fn main() {
            let mut a = 1u8; let r = &mut a; let 0..=255 = a; *r = 1;
        }")

; A variant is not tested if it is the only one,
; or, in rustc 1.87.0, if the others have no values.

(check :ok
       "enum F { A(u8, u8) }
        fn main() {
            let mut e = F::A(1, 2);
            let F::A(ref mut x, _) = e; let F::A(_, ref mut y) = e; *x = 1;
        }")

(check-each (:ok :ok :lost :lost)
            "enum V {} enum F { A(u8, u8), B(V) }
             fn main() {
                 let mut e = F::A(1, 2); let r = &mut e;
                 let F::A(_, _) = e;
                 match *r { F::A(ref mut x, _) => { *x = 1; } _ => {} }
             }")

; The elements of an array in a pattern do not overlap.

(check :ok
       "fn main() {
            let mut a = [1u8, 2u8];
            let [ref mut x, ref mut y] = a; *x = 3; *y = 4;
        }")

(check :lost
       "fn main() {
            let mut a = [1u8, 2u8, 3u8];
            let [ref mut x, ..] = a; let [r @ .., _] = &mut a; *x = 3;
        }")

; A match uses the whole scrutinee if all its tests may fail,
; also if its patterns are exhaustive, but for booleans.

(check :moved
       "struct T(u8); enum F { A, B }
        fn main() {
            let s = (T(1), F::A); let t = s.0;
            match s { (_, F::A) => {} (_, F::B) => {} }
        }")

(check :moved
       "struct T(u8);
        fn main() {
            let s = (T(1), 2u8); let t = s.0;
            match s { (_, 0..=9) => {} (_, 10..=255) => {} }
        }")

(check :ok
       "struct T(u8);
        fn main() {
            let s = (T(1), true); let t = s.0;
            match s { (_, true) => {} (_, false) => {} }
        }")

(check :ok
       "struct T(u8);
        fn main() {
            let s = (T(1), 2u8); let t = s.0;
            match s { (_, 2) => {} _ => {} }
        }")

;;;;;;;;;;;;;;;;;;;;

; Guards.

(check :lost
       "fn main() {
            let mut a = 1u8;
            match a { 1 if { a = 2; true } => {} _ => {} }
        }")

(check :ok
       "fn main() {
            let mut s = (1u8, 2u8);
            match s { (1, _) if { s.1 = 3; true } => {} _ => {} }
        }")

; In a guard, a name that is bound by value is the place that it matches.

(check :ok
       "fn main() {
            let a = 1u8; let b = 2u8; let mut r = &b;
            match a { x if { r = &x; true } => { let y = *r; } _ => {} }
            let y = *r;
        }")

(check :lost
       "fn main() {
            let mut a = 1u8; let b = 2u8; let mut r = &b;
            match a { x if { r = &x; false } => {} _ => {} }
            a = 3; let y = *r;
        }")

(check :lost
       "fn main() {
            let a = 1u8; let b = 2u8; let p = &b; let mut rr = &p;
            match a { ref x if { rr = &x; true } => {} _ => {} }
            let y = **rr;
        }")

(check :moved-out
       "struct T(u8);
        fn g(t: T) -> bool { true }
        fn main() { let a = T(1); match a { x if g(x) => {} _ => {} } }")

(check :shared
       "fn main() {
            let mut a = 1u8;
            match a { ref mut x if { *x = 2; true } => {} _ => {} }
        }")

(check :ok
       "fn main() {
            let mut a = 1u8;
            match a { ref mut x if *x == 2 => { *x = 3; } _ => {} }
        }")

(check :lost
       "fn main() {
            let mut a = 1u8;
            match a { ref mut x if a == 2 => { *x = 3; } _ => {} }
        }")

; The places that other arms test have loans too,
; which are no conflict for the binding,
; and which are new in each iteration.

(check :ok
       "fn main() {
            let mut a = true;
            match a { ref mut x if *x => { *x = false; } true => {} _ => {} }
        }")

(check :ok
       "fn f(c: bool) {
            let mut i = 0u8;
            while c { i += 1; match i { 2..7 if c => {} _ => {} } }
        }
        fn main() {}")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Temporaries.

(check :lost
       "fn g() -> u8 { 1 }
        fn h(r: &u8) -> &u8 { r }
        fn main() { let r = h(&g()); let y = *r; }")

(check :ok
       "fn g() -> u8 { 1 }
        fn main() { let r = &g(); let y = *r; }")

(check :ok
       "fn g() -> u8 { 1 }
        fn h(r: &u8) -> &u8 { r }
        fn main() { let y = *h(&g()); }")

; A constant is never freed.

(check :ok
       "fn main() { let mut r = &1u8; { r = &2u8; } let y = *r; }")

(check :ok
       "fn h(r: &u8) -> &u8 { r }
        fn main() { let r = h(&1u8); let y = *r; }")

; The temporaries of the tail of a block end earlier in the edition 2024.

(check-each (:ok :lost :ok :lost)
            "fn g() -> u8 { 1 }
             fn h(r: &u8) -> &u8 { r }
             fn main() { let y = *{ h(&g()) }; }")

; A let extends the temporaries of the elements of a tuple,
; but not those of the value of a break.

(check :ok
       "fn g() -> u8 { 1 }
        fn main() { let t = (&g(),); let y = *t.0; }")

(check :lost
       "fn g() -> u8 { 1 }
        fn main() { let t = (loop { break &g(); },); let y = *t.0; }")
