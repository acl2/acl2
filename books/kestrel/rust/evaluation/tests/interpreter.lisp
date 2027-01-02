; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../interpreter-correctness")
(include-book "../../types/adjustments")
(include-book "../../types/elaborator")
(include-book "../../resolve/resolver")
(include-book "../../syntax/parser-entry-points")

(include-book "std/strings/decimal" :dir :system)
(include-book "std/testing/assert-bang" :dir :system)

; Tests of the interpreter, and of the relation of evaluation on its runs.
; Each test runs the function probe of a crate,
; in rustc 1.87.0 and 1.100.0, in the editions 2021 and 2024,
; with and without overflow checks.
; The expected results are what the program prints
; when rustc compiles it and it prints the value with {:?}, or its panic.
; For each run, the relation accepts the derivation that is built from it.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; What the program prints.

(mutual-recursion

 (defun debug-string (val)
   (declare (xargs :mode :program))
   (val-case val
             :int (str::int-to-dec-string val.value)
             :bool (if val.value "true" "false")
             :tuple (str::cat "("
                              (debug-strings val.elements)
                              (if (equal (len val.elements) 1) "," "")
                              ")")
             :array (str::cat "[" (debug-strings val.elements) "]")
             :otherwise "?"))

 (defun debug-strings (vals)
   (declare (xargs :mode :program))
   (cond ((endp vals) "")
         ((endp (cdr vals)) (debug-string (car vals)))
         (t (str::cat (debug-string (car vals))
                      ", "
                      (debug-strings (cdr vals)))))))

(defun outcome-string (outcome)
  (declare (xargs :mode :program))
  (expression-outcome-case
   outcome
   :value (debug-string outcome.value)
   :stop (stop-case
          outcome.stop
          :panic (str::cat "panic: "
                           (panic-reason-message outcome.stop.reason))
          :undefined "undefined behavior"
          :stuck (str::cat "stuck: " outcome.stop.info)
          :out-of-fuel "out of fuel"
          :otherwise "?")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The run of a function, after all steps before it.

(defun adjusted-crate-of-string (string version edition)
  (declare (xargs :mode :program))
  (b* ((parsed (rust$::parse-utf-8-string string edition version "test"))
       ((unless (rust$::parsed-unitp parsed)) (mv (list :parser parsed) nil))
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed)))
       ((when erp) (mv (list :resolver erp) nil))
       ((mv erp crate) (elaborate-crate crate version edition))
       ((when erp) (mv (list :elaborator erp) nil))
       ((mv erp crate) (adjust-crate crate))
       ((when erp) (mv (list :adjuster erp) nil)))
    (mv nil crate)))

(defun run-probe (string version edition checks fuel)
  (declare (xargs :mode :program))
  (b* (((mv erp crate) (adjusted-crate-of-string string version edition))
       ((when erp) erp)
       ((mv okp env) (crate-eval-env crate version edition checks))
       ((unless okp) :no-signatures)
       ((mv found item) (item-list-function "probe"
                                            (rust$::crate->items crate)))
       ((unless found) :no-probe)
       (st (eval-state-initial))
       ((mv outcome new-st) (interpret-function item nil env st fuel))
       (deriv (derive-function item nil env st fuel))
       ((unless (or (not (expression-outcome-of-rust-p outcome))
                    (and (function-evaluation-p item nil env st deriv)
                         (function-derivation-gives-p deriv outcome new-st))))
        (list :no-derivation (outcome-string outcome))))
    (outcome-string outcome)))

; An expected result is a string, for all eight settings,
; or (:checks on off), by whether overflow is checked,
; or (:editions r2021 r2024), or (:versions r1.87.0 r1.100.0).

(defun expected-result (expected version edition checks)
  (declare (xargs :mode :program))
  (case-match expected
    ((':checks on off) (if checks on off))
    ((':editions r2021 r2024) (if (edition-case edition :2021) r2021 r2024))
    ((':versions r1.87.0 r1.100.0)
     (if (version-case version :1.87.0) r1.87.0 r1.100.0))
    (& expected)))

(defconst *settings*
  (list (list (version-1.87.0) (edition-2021) t)
        (list (version-1.87.0) (edition-2021) nil)
        (list (version-1.87.0) (edition-2024) t)
        (list (version-1.87.0) (edition-2024) nil)
        (list (version-1.100.0) (edition-2021) t)
        (list (version-1.100.0) (edition-2021) nil)
        (list (version-1.100.0) (edition-2024) t)
        (list (version-1.100.0) (edition-2024) nil)))

(defun differences (settings string expected fuel)
  (declare (xargs :mode :program))
  (b* (((when (endp settings)) nil)
       ((list version edition checks) (car settings))
       (result (run-probe string version edition checks fuel))
       (expected1 (expected-result expected version edition checks))
       (rest (differences (cdr settings) string expected fuel)))
    (if (equal result expected1)
        rest
      (cons (list (car settings) result) rest))))

; The functions t and z give a digit or 0, and add a digit to a trace,
; which shows the order of evaluation.
; The function f gives a value that is not a constant,
; and id a reference whose temporary is not extended by a let.

(defconst *prelude*
  "struct P { a: u8, b: u8 }
   struct T2(u8, u8);
   struct S(u8);
   struct U;
   enum E { A, B(u8) }
   fn t(o: &mut u64, n: u8) -> u8 { *o = *o * 10u64 + n as u64; n }
   fn z(o: &mut u64, n: u8) -> usize { *o = *o * 10u64 + n as u64; 0usize }
   fn id8(x: i8) -> i8 { x }
   fn idu(x: u8) -> u8 { x }
   fn id32(x: i32) -> i32 { x }
   fn f() -> u8 { 1 }
   fn g() -> S { S(1) }
   fn h() -> [u8; 2] { [1, 2] }
   fn id(x: &u8) -> &u8 { x }
   fn us(x: ()) -> bool { true }
   fn main() {}
   ")

(defun probe-differences (items type body expected)
  (declare (xargs :mode :program))
  (differences *settings*
               (str::cat *prelude*
                         items
                         " fn probe() -> " type " { " body " }")
               expected
               1000))

(defmacro test-run (type body expected &key (items '""))
  `(assert! (equal (probe-differences ,items ,type ,body ',expected) nil)))

; The body reads through references, and none of them dangles;
; or one does, for which rustc reports an error.

(defmacro test-scopes (body expected &key (items '""))
  `(test-run "()"
             ,body
             ,(sublis '((:live . "()") (:dangling . "undefined behavior"))
                      expected)
             :items ,items))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The order of evaluation: an assignment evaluates its right side first.

(test-run "(u64, [u8; 1])"
          "let mut o = 0; let mut a = [0u8];
           a[z(&mut o, 1)] = t(&mut o, 2); (o, a)"
          "(21, [2])")
(test-run "(u64, [u8; 1])"
          "let mut o = 0; let mut a = [1u8];
           a[z(&mut o, 1)] += t(&mut o, 2); (o, a)"
          "(21, [3])")
(test-run "([u8; 2], usize)"
          "let mut i = 0; let mut a = [0u8, 0u8]; a[i] = { i = 1; 10 }; (a, i)"
          "([0, 10], 1)")
(test-run "u8" "let mut x = 0u8; x += { x = 5; 1 }; x" "6")
(test-run "u8" "let mut x = 2u8; x *= { x += 3; x }; x" "25")
(test-run "(u8, u8)"
          "let mut x = 1u8; let mut y = 7u8; *{ x = 5; &mut y } = x; (x, y)"
          "(5, 1)")
(test-run "u64"
          "let mut o = 0; let mut a = [[1u8]];
           a[z(&mut o, 1)][z(&mut o, 2)] = t(&mut o, 3); o"
          "312")

; An index is checked before the next one is evaluated.

(test-run "u8"
          "let a = [[1u8]]; let i = 5usize; a[i][{ 1u8 / idu(0); 0 }]"
          "panic: index out of bounds: the len is 1 but the index is 5")

; Operands are evaluated from left to right, and copied at once.

(test-run "u8" "let mut x = 1u8; x + { x = 5; x }" "6")
(test-run "bool" "let mut x = 1u8; x < { x = 0; 1 }" "false")
(test-run "(u8, u8)" "let mut x = 1u8; (x, { x = 5; x })" "(1, 5)")
(test-run "[u8; 3]" "let mut x = 1u8; [x, { x = 5; x }, x]" "[1, 5, 5]")
(test-run "(u8, u8)"
          "let mut x = 1u8; k(x, { x = 5; x })"
          "(1, 5)"
          :items "fn k(a: u8, b: u8) -> (u8, u8) { (a, b) }")

; The fields of a struct expression are evaluated as they are written,
; and then the base, of which only the missing fields are copied.

(test-run "(u64, u8)"
          "let mut o = 0; let p = P { b: t(&mut o, 1), a: t(&mut o, 2) };
           (o, p.b)"
          "(12, 1)")
(test-run "(u64, u8)"
          "let mut o = 0;
           let p = P { b: t(&mut o, 1),
                       ..{ t(&mut o, 2); P { a: 3, b: 4 } } };
           (o, p.a)"
          "(12, 3)")
(test-run "(u8, u8)"
          "let mut s = P { a: 1, b: 2 };
           let q = P { a: { s.b = 9; 5 }, ..s }; (q.a, q.b)"
          "(5, 9)")
(test-run "(u8, u8)"
          "let b = 2u8; let a = 1u8; let p = P { b, a };
           let P { a: x, b } = p; (x, b)"
          "(1, 2)")
(test-run "(u8, u8)"
          "let s = T2(1, 2); let r = T2 { 1: 9, ..s }; (r.0, r.1)"
          "(1, 9)")

; The element of an array [e; n] is evaluated once, also if n is 0.

(test-run "(u64, [u8; 0])"
          "let mut o = 0; let a = [t(&mut o, 1); 0]; (o, a)"
          "(1, [])")
(test-run "(u64, [u8; 3])"
          "let mut o = 0; let a = [t(&mut o, 1); 3]; (o, a)"
          "(1, [1, 1, 1])")

; Lazy operators.

(test-run "u64"
          "let mut o = 0; t(&mut o, 1) == 2 && t(&mut o, 2) == 2;
           t(&mut o, 3) == 3 || t(&mut o, 4) == 2; o"
          "13")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A place is read when it is used, after its operands are evaluated:
; an assignment in the index changes the array or the pointer.

(test-run "u8" "let mut a = [1u8, 2u8]; a[{ a = [7, 8]; 0 }]" "7")
(test-run "u8"
          "let a = [1u8, 2u8]; let b = [7u8, 8u8]; let mut p = &a;
           p[{ p = &b; 0 }]"
          "7")
(test-run "u8"
          "let a = [[1u8]]; let b = [[7u8]]; let mut p = &a;
           p[0][{ p = &b; 0 }]"
          "7")
(test-run "u8"
          "let a = [1u8]; let b = [7u8]; let mut p = &a;
           let r = &p[{ p = &b; 0 }]; *r"
          "7")
(test-run "(u8, u8)"
          "let mut a = [1u8]; let mut b = [7u8];
           { let mut p = &mut a; p[{ p = &mut b; 0 }] = 3; } (a[0], b[0])"
          "(1, 3)")
(test-run "(u8, u8)"
          "let mut a = [1u8]; let mut b = [7u8];
           { let mut p = &mut a; p[{ p = &mut b; 0 }] += 3; } (a[0], b[0])"
          "(1, 10)")
(test-run "u8"
          "let a = [1u8]; let b = [7u8]; let mut p = &a;
           match p[{ p = &b; 0 }] { x => x }"
          "7")
(test-run "(u8, u8)"
          "let mut a = 1u8; let mut b = 2u8;
           { let mut p = &mut a; *p = { p = &mut b; 9 }; } (a, b)"
          "(1, 9)")

; A field is not looked up before that either:
; the pointer dangles before the assignment in the index.

(test-run "u8"
          "let b = A { x: [2u8] }; let mut p = &b;
           { let a = A { x: [1u8] }; p = &a; }
           p.x[{ p = &b; 0 }]"
          "2"
          :items "struct A { x: [u8; 1] }")

; An index is checked also where the element is not read.

(test-run "u64"
          "let i = 5usize; let a = [1u8]; let _ = a[i]; 0"
          "panic: index out of bounds: the len is 1 but the index is 5")
(test-run "u64"
          "let i = 5usize; let a = [1u8]; let r = &a[i]; 0"
          "panic: index out of bounds: the len is 1 but the index is 5")
(test-run "u64"
          "let i = 5usize; [1u8][i]; 0"
          "panic: index out of bounds: the len is 1 but the index is 5")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Matching: a guard is tried for each way in which the pattern matches.

(test-run "u64"
          "let mut o = 0;
           match 1u8 { 1 | _ if { t(&mut o, 1); false } => {} _ => {} } o"
          "11")
(test-run "u64"
          "let mut o = 0;
           match ((1u8, 2u8), (3u8, 4u8)) {
             ((a, _) | (_, a), (b, _) | (_, b))
               if { t(&mut o, a); t(&mut o, b); false } => {}
             _ => {}
           }
           o"
          "13142324")
(test-run "(u64, u8)"
          "let mut o = 0;
           let r = match (1u8, 2u8, 3u8) {
             (a, _, _) | (_, a, _) | (_, _, a)
               if { t(&mut o, a); a == 2 } => a,
             _ => 0
           };
           (o, r)"
          "(12, 2)")

; A binding by value is copied when the guard has succeeded.

(test-run "(u8, usize)"
          "let a = [1u8, 2]; let mut i = 0;
           match a[i] { x if { i = 1; true } => (x, i), _ => (0, 0) }"
          "(1, 1)")
; In the guard, its name is the place that it matches.
; So a reference to it can be used in the body, in the next arm,
; and after the match.

(test-run "u8"
          "let a = 1u8; let b = 2u8; let mut r = &b;
           match a { x if { r = &x; true } => *r, _ => 0 }"
          "1")
(test-run "u8"
          "let a = 1u8; let b = 2u8; let mut r = &b;
           match a { x if { r = &x; false } => 0, _ => *r }"
          "1")
(test-run "u8"
          "let a = (1u8, 2u8); let mut r = &a.1;
           match a { (x, 2) if { r = &x; true } => {} _ => {} } *r"
          "1")
(test-run "u8"
          "let a = 1u8; let b = 2u8; let mut r = &b;
           match a {
             x if match x { z if { r = &z; true } => true, _ => false } => *r,
             _ => 0
           }"
          "1")
(test-run "u8"
          "let a = (1u8, 2u8); let mut r = &a.0;
           match a { (x, _) | (_, x) if { r = &x; x == 2 } => *r, _ => 0 }"
          "2")
(test-run "(u8, u8)"
          "let e = E::B(3); let b = 2u8; let mut r = &b;
           match e { E::B(x) if { r = &x; *r == 3 } => (x, *r), _ => (0, 0) }"
          "(3, 3)")

; A binding by ref is made before the guard, and lives as long as the arm.

(test-run "u8"
          "let a = 1u8; let b = 2u8; let p = &b; let mut rr = &p;
           match a { ref x if { rr = &x; true } => **rr, _ => 0 }"
          "1")
(test-run "u8"
          "let a = 1u8; let b = 2u8; let p = &b; let mut rr = &p;
           match a { ref x if { rr = &x; false } => 0, _ => **rr }"
          "undefined behavior")
(test-run "(u8, u8)"
          "let mut a = 1u8; let b = 2u8; let mut r = &b;
           let c = match a {
             ref mut x if { r = &*x; true } => { let y = *r; *x = 5; y }
             _ => 0
           };
           (c, a)"
          "(1, 5)")

; The temporaries of a guard end with it.

(test-run "u8"
          "let a = 1u8; let b = 2u8; let mut r = &b;
           match a { _ if { r = id(&f()); true } => *r, _ => 0 }"
          "undefined behavior")

(test-run "(u8, u8)"
          "let mut x = 1u8; match x { a => { x = 5; (a, x) } }"
          "(1, 5)")
(test-run "u8"
          "let mut x = 1u8; match x { ref mut a => { *a = 5; } } x"
          "5")
(test-run "(u8, u8)"
          "let x = 7u8; match x { a @ 1..=9 => (a, x), _ => (0, 0) }"
          "(7, 7)")
(test-run "bool" "match 5usize { 6.. => true, ..=5 => false }" "false")

; Patterns in a let and in parameters.

(test-run "u8" "let ((a, _) | (_, a)) = (1u8, 2u8); a" "1")
(test-run "(u8, u8, u8)"
          "let a = [1u8, 2, 3, 4]; let [x, .., y] = a;
           let (z, ..) = (7u8, 8u8, 9u8); (x, y, z)"
          "(1, 4, 7)")
(test-run "(u8, [u8; 2], u8)"
          "let [a, r @ .., b] = [1u8, 2, 3, 4]; (a, r, b)"
          "(1, [2, 3], 4)")
(test-run "[u8; 3]"
          "let mut v = [1u8, 2, 3]; let [_, ref mut r @ ..] = v;
           r[1] = 9; *r = [r[1], 7]; v"
          "[1, 9, 7]")
(test-run "u8"
          "k((1, 2), [3, 4], &5, 6)"
          "42"
          :items "fn k((a, b): (u8, u8), [c, _]: [u8; 2], &d: &u8, mut e: u8)
                    -> u8 {
                    e += 1; a + b * c + d * e
                  }")

; Variants.

(test-run "(u8, u8, u8)"
          "(sum(&F::A), sum(&F::B(1, 2)), sum(&F::C { y: 5, x: 4 }))"
          "(0, 3, 20)"
          :items "enum F { A, B(u8, u8), C { x: u8, y: u8 } }
                  fn sum(e: &F) -> u8 {
                    match e {
                      F::A => 0,
                      F::B(x, y) => *x + *y,
                      F::C { x, y: z } => *x * *z
                    }
                  }")
(test-run "u8"
          "let mut e = E::B(1);
           match &mut e { E::B(x) => { *x = 7; } _ => {} }
           match e { E::B(x) => x, _ => 0 }"
          "7")
(test-run "bool" "match U { U => true }" "true")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Arithmetic: an overflow panics or wraps.

(test-run "u8"
          "idu(200) + idu(100)"
          (:checks "panic: attempt to add with overflow" "44"))
(test-run "i8"
          "id8(100) * id8(2)"
          (:checks "panic: attempt to multiply with overflow" "-56"))
(test-run "i8"
          "-id8(-128)"
          (:checks "panic: attempt to negate with overflow" "-128"))
(test-run "i8" "-(128i8)" "-128")
(test-run "i8"
          "-{ 128i8 }"
          (:checks "panic: attempt to negate with overflow" "-128"))
(test-run "u8"
          "idu(1) << 9i32"
          (:checks "panic: attempt to shift left with overflow" "2"))
(test-run "u8"
          "let mut x = idu(1); x <<= id32(300); x"
          (:checks "panic: attempt to shift left with overflow" "16"))

; A division panics with and without the checks.

(test-run "u8" "idu(1) / idu(0)" "panic: attempt to divide by zero")
(test-run "u8"
          "idu(1) % idu(0)"
          "panic: attempt to calculate the remainder with a divisor of zero")
(test-run "i8"
          "id8(-128) / id8(-1)"
          "panic: attempt to divide with overflow")

(test-run "(u8, i8, bool)" "(!idu(1), !id8(1), !true)" "(254, -2, false)")
(test-run "(u32, u8, i64, u8, i8, u32)"
          "(id8(-1) as u32, id32(300) as u8, true as i64,
            '\\u{1F600}' as u8, idu(200) as i8, '\\u{1F600}' as u32)"
          "(4294967295, 44, 1, 0, -56, 128512)")
(test-run "u8"
          "let mut x = 0b1100u8; x |= 3; x &= 0b1010; x ^= 0xff; x <<= 1;
           x >>= 2; x -= 1; x /= 3; x %= 11; x"
          "8")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Control: labels, and the values of loops and of labeled blocks.

(test-run "u64"
          "let mut o = 0;
           'a: loop {
             t(&mut o, 1);
             loop { t(&mut o, 2); if o > 1000 { break 'a; } continue 'a; }
           }
           o"
          "1212")
(test-run "u8"
          "let mut o = 0;
           let x = 'a: {
             if t(&mut o, 1) == 1 { break 'a 5u8; }
             t(&mut o, 2);
             6u8
           };
           x + o as u8"
          "6")
(test-run "u8"
          "let mut n = 1u8; let x = loop { n *= 2; if n > 50 { break n + 1; } };
           x"
          "65")
(test-run "u64"
          "let mut o = 0; let mut i = 0;
           while i < 6u8 { i += 1; if i % 2 == 0 { continue; } t(&mut o, i); }
           o"
          "135")
(test-run "u64"
          "let mut o = 0; let mut n = 3u8;
           while let 1..=9 = n { t(&mut o, n); n -= 1; } o"
          "321")
(test-run "(u8, u8)"
          "(k(E::A), k(E::B(4)))"
          "(9, 4)"
          :items "fn k(x: E) -> u8 { if let E::B(y) = x { y } else { 9 } }")
(test-run "(u8, u8, u8)"
          "(k(1), k(4), k(8))"
          "(1, 2, 3)"
          :items "fn k(x: u8) -> u8 {
                    if x < 3 { 1 } else if x < 6 { 2 } else { 3 }
                  }")

; A return in the middle of an expression, and out of two loops.

(test-run "u64"
          "let mut o = 0; w(t(&mut o, 1), return o); 5"
          "1"
          :items "fn w(a: u8, b: u8) {}")
(test-run "u8"
          "k(6)"
          "12"
          :items "fn k(n: u8) -> u8 {
                    loop {
                      let mut i = 0;
                      while true { i += 1; if i == n { return i * 2; } }
                    }
                  }")

; A panic ends the run.

(test-run "u64"
          "let mut o = 0; w(1 / idu(0), t(&mut o, 1)); o"
          "panic: attempt to divide by zero"
          :items "fn w(a: u8, b: u8) {}")

; Blocks and statements.

(test-run "(u8, u8)"
          "let x = 1u8; let y = { let x = x + 1; let x = x * 10; x }; (x, y)"
          "(1, 20)")
(test-run "()" ";;" "()")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Programs.

(test-run "u64"
          "fact(21)"
          (:checks "panic: attempt to multiply with overflow"
                   "14197454024290336768")
          :items "fn fact(n: u64) -> u64 {
                    if n == 0 { 1 } else { n * fact(n - 1) }
                  }")
(test-run "u32"
          "fib(12)"
          "144"
          :items "fn fib(n: u32) -> u32 {
                    match n { 0 | 1 => n, _ => fib(n - 1) + fib(n - 2) }
                  }")
(test-run "[u8; 5]"
          "let mut a = [5u8, 3, 9, 1, 4]; let mut i = 0;
           while i < 5 {
             let mut j = 0;
             while j < 4 - i {
               if a[j] > a[j + 1] {
                 let x = a[j]; a[j] = a[j + 1]; a[j + 1] = x;
               }
               j += 1;
             }
             i += 1;
             if i == 4 { break; }
           }
           a"
          "[1, 3, 4, 5, 9]")
(test-run "(usize, usize)"
          "let a = [1u8, 3, 5, 7, 9, 11, 13]; (search(&a, 11), search(&a, 4))"
          "(5, 7)"
          :items "fn search(a: &[u8; 7], x: u8) -> usize {
                    let mut l = 0; let mut h = 7;
                    while l < h {
                      let m = l + (h - l) / 2;
                      if a[m] == x { return m; }
                      if a[m] < x { l = m + 1; } else { h = m; }
                    }
                    7
                  }")
(test-run "[[u8; 2]; 2]"
          "let a = [[1u8, 2], [3, 4]]; let b = [[5u8, 6], [7, 8]];
           let mut c = [[0u8; 2]; 2]; let mut i = 0;
           while i < 2 {
             let mut j = 0;
             while j < 2 {
               let mut k = 0;
               while k < 2 { c[i][j] += a[i][k] * b[k][j]; k += 1; }
               j += 1;
             }
             i += 1;
           }
           c"
          "[[19, 22], [43, 50]]")
(test-run "(u8, u8)"
          "let mut p = (1u8, 2u8); swap(&mut p.0, &mut p.1); p"
          "(2, 1)"
          :items "fn swap(a: &mut u8, b: &mut u8) {
                    let x = *a; *a = *b; *b = x;
                  }")
(test-run "u8"
          "let mut a = 1u8; let mut b = 2u8; let mut p = &mut a;
           { let q = &mut p; **q = 8; *q = &mut b; **q += 1; }
           *p = *p * 2; a + b"
          "14")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; How long temporaries live.
; The initializer of a let: some of its temporaries live as long as the local.

(test-scopes "let r = &f(); *r;" :live)
(test-scopes "let r = id(&f()); *r;" :dangling)
(test-scopes "let r = &&f(); **r;" :live)
(test-scopes "let r = &g().0; *r;" :live)
(test-scopes "let r = &h()[0]; *r;" :live)
(test-scopes "let r = (&f(), 1); *r.0;" :live)
(test-scopes "let r = [&f()]; *r[0];" :live)
(test-scopes "let r = [&f(); 2]; *r[0];" :dangling)
(test-scopes "let r = { &f() }; *r;" :live)
(test-scopes "let r = if f() == 1 { &f() } else { &f() }; *r;" :live)
(test-scopes "let r = match f() { 1 => &f(), _ => &f() }; *r;" :live)
(test-scopes "let r = loop { break &f(); }; *r;" :dangling)
(test-scopes "let r = *&&f(); *r;" :dangling)
(test-scopes "let ref r = f(); *r;" :live)
(test-scopes "let ref r = *id(&f()); *r;" :dangling)
(test-scopes "let (ref r, _) = (f(), 1); *r;" :live)
(test-scopes "let &ref r = *&&f(); *r;" :dangling)

; The end of a statement, and of the tail of a block.

(test-scopes "let mut r = &0; (r = id(&f()), 1).1; *r;" :dangling)
(test-scopes "let mut r = &0; (r = id(&f()), *r).1;" :live)
(test-scopes "let mut r = &0; r = &f(); *r;" :dangling)
(test-scopes "let x = *{ id(&f()) };" (:editions :live :dangling))
(test-scopes "let x = *'a: { id(&f()) };" (:editions :live :dangling))
(test-scopes "let x = *'a: { break 'a id(&f()); };" :dangling)
(test-scopes "let x = *loop { break id(&f()) };" :dangling)

; Conditions, branches, and arms.

(test-scopes "let x = *if f() == 1 { id(&f()) } else { id(&f()) };" :dangling)
(test-scopes "let mut r = &0; if us(r = id(&f())) { *r; }" :dangling)
(test-scopes "let mut r = &0; if let (_, 1) = (r = id(&f()), 1) { *r; }" :live)
(test-scopes "let mut r = &0;
              if let (_, 2) = (r = id(&f()), 1) {} else { *r; }"
             (:editions :live :dangling))
(test-scopes "let mut r = &0; (if let (_, 1) = (r = id(&f()), 1) {}, *r);"
             (:editions :live :dangling))
(test-scopes "let mut r = &0;
              while let (_, 1) = (r = id(&f()), 1) { *r; break; }"
             :live)
(test-scopes "let mut r = &0;
              (while let (_, 1) = (r = id(&f()), 1) { break; }, *r);"
             :dangling)
(test-scopes "let mut r = &0; (match (r = id(&f()), 1) { _ => {} }, *r);" :live)
(test-scopes "let x = *match f() { _ => id(&f()) };" :dangling)
(test-scopes "let mut r = &0;
              match f() { _ if us(r = id(&f())) => { *r; } _ => {} }"
             :dangling)
(test-scopes "let mut r = &0; us(r = id(&f())) && *r == 1;" :dangling)
(test-scopes "let mut r = &0; (f() == 1 && us(r = id(&f())), *r);" :dangling)
(test-scopes "let mut r = &0; (f() == 2 || us(r = id(&f())), *r);" :dangling)

; Locals. A reference that dangles may be copied, but not read.

(test-scopes "let mut r = &0; { let x = 1; r = &x; } r;" :live)
(test-scopes "let mut r = &0; { let x = 1; r = &x; } *r;" :dangling)
(test-scopes "let mut r = &0; { let x = 1; r = &x; } match *r { ref y => {} }"
             :live)
(test-scopes "let mut r = &0; { let x = 1; r = &x; }
              match *r { 1 => {} _ => {} }"
             :dangling)
(test-scopes "let mut r = &0; { let x = 1; r = &x; } k(r);"
             :live
             :items "fn k(&_: &u8) {}")
(test-scopes "let mut r = &0; { let x = 1; r = &x; } k(r);"
             :dangling
             :items "fn k(&x: &u8) {}")

; A reference into a variant that is no longer the active one.

(test-scopes "let mut e = E::B(1); let mut d = 0;
              let p = match &mut e { E::B(x) => x, E::A => &mut d };
              e = E::B(2); *p;"
             :live)
(test-scopes "let mut e = E::B(1); let mut d = 0;
              let p = match &mut e { E::B(x) => x, E::A => &mut d };
              e = E::A; *p;"
             :dangling)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Fuel: a run needs as much as its calls are nested and its loops iterate.

(defun run-with-fuel (body fuel)
  (declare (xargs :mode :program))
  (run-probe (str::cat *prelude*
                       "fn down(n: u8) -> u8 {
                          if n == 0 { 7 } else { down(n - 1) }
                        }
                        fn probe() -> u8 { " body " }")
             (version-1.100.0)
             (edition-2024)
             t
             fuel))

(assert! (equal (run-with-fuel "loop {}" 1000) "out of fuel"))
(assert! (equal (run-with-fuel "down(3)" 5) "7"))
(assert! (equal (run-with-fuel "down(3)" 4) "out of fuel"))
(assert! (equal (run-with-fuel "down(3); down(3); down(3)" 5) "7"))
(assert! (equal (run-with-fuel "let mut i = 0u8; while i < 3 { i += 1; } i" 5)
                "3"))
(assert! (equal (run-with-fuel "let mut i = 0u8; while i < 3 { i += 1; } i" 4)
                "out of fuel"))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Crates.

(defun run-crate (string)
  (declare (xargs :mode :program))
  (b* (((mv erp crate) (adjusted-crate-of-string string
                                                 (version-1.100.0)
                                                 (edition-2024)))
       ((when erp) erp)
       (outcome (interpret-crate crate
                                 (version-1.100.0)
                                 (edition-2024)
                                 t
                                 100)))
    (list (outcome-string outcome)
          (crate-evaluation-p crate
                              (version-1.100.0)
                              (edition-2024)
                              t
                              (derive-crate crate
                                            (version-1.100.0)
                                            (edition-2024)
                                            t
                                            100)))))

(assert! (equal (run-crate "fn f(x: u8) -> u8 { x + 1 } fn main() { f(1); }")
                '("()" t)))
(assert! (equal (run-crate "fn f(x: u8) -> u8 { x + 1 } fn main() { f(255); }")
                '("panic: attempt to add with overflow" t)))

; A crate that is not well typed can be stuck, and then it has no derivation.
; This one is run without the steps that check it.

(defun run-unchecked (string)
  (declare (xargs :mode :program))
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2024)
                                          (version-1.100.0)
                                          "test"))
       (crate (rust$::parsed-unit->crate parsed))
       (outcome (interpret-crate crate
                                 (version-1.100.0)
                                 (edition-2024)
                                 t
                                 100)))
    (list (expression-outcome-of-rust-p outcome)
          (crate-evaluation-p crate
                              (version-1.100.0)
                              (edition-2024)
                              t
                              (derive-crate crate
                                            (version-1.100.0)
                                            (edition-2024)
                                            t
                                            100)))))

(assert! (equal (run-unchecked "fn main() { 1u8 + 2u8; }") '(t t)))
(assert! (equal (run-unchecked "fn main() { 1u8 + true; }") '(nil nil)))
(assert! (equal (run-unchecked "fn main() { 1u8(); }") '(nil nil)))
(assert! (equal (run-unchecked "fn main() { if 1u8 {} }") '(nil nil)))
(assert! (equal (run-unchecked "fn main() { (1u8, 2u8).2; }") '(nil nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Theorems on what two crates evaluate to.
; They use the relation between the interpreter and the judgments.

(acl2::controlled-configuration)

(defun crate-constant (name string)
  (declare (xargs :mode :program))
  (b* (((mv erp crate) (adjusted-crate-of-string string
                                                 (version-1.100.0)
                                                 (edition-2024)))
       ((when erp) (er hard 'crate-constant "~x0" erp)))
    `(defconst ,name ',crate)))

; This crate evaluates to its panic, and to no other outcome.
; One run of the interpreter shows it.

(make-event
 (crate-constant '*crate-that-panics*
                 "fn f(x: u8) -> u8 { x + 1 } fn main() { f(255); }"))

(defruled crate-that-panics-evaluates-to-its-panic
  (b* ((panic (expression-outcome-stop
               (stop-panic (panic-reason-overflow (overflow-operation-add))))))
    (equal (crate-evaluates-to-p *crate-that-panics*
                                 (version-1.100.0)
                                 (edition-2024)
                                 t
                                 outcome)
           (equal (expression-outcome-fix outcome) panic)))
  :enable (crate-evaluates-to-p-is-interpret-crate-gives-p
           interpret-crate-gives-p)
  :use ((:instance interpret-crate-gives-p-suff
                   (crate *crate-that-panics*)
                   (version (version-1.100.0))
                   (edition (edition-2024))
                   (overflow-checks t)
                   (fuel 10))
        (:instance interpret-crate-with-enough-fuel
                   (crate *crate-that-panics*)
                   (version (version-1.100.0))
                   (edition (edition-2024))
                   (overflow-checks t)
                   (fuel1 10)
                   (fuel2 (interpret-crate-gives-p-witness *crate-that-panics*
                                                           (version-1.100.0)
                                                           (edition-2024)
                                                           t
                                                           outcome)))))

; This crate does not end, so it evaluates to nothing, in any setting.

(make-event (crate-constant '*crate-that-loops* "fn main() { loop {} }"))

; An induction on the fuel, with the state after each iteration.

(defun loop-state-induct (st fuel)
  (declare (xargs :measure (nfix fuel)
                  :hints (("Goal" :in-theory (enable nfix zp o-p o-finp o<)))
                  :verify-guards nil))
  (b* (((when (zp fuel)) st)
       ((mv & st) (eval-state-enter-scope (eval-state-fix st))))
    (loop-state-induct (eval-state-exit-scope st) (1- fuel))))

(defruled empty-loop-runs-out-of-fuel
  (b* (((mv outcome &) (interpret-infinite-loop label block env st fuel)))
    (implies (and (natp fuel)
                  (endp (block-statements block))
                  (not (block-tail block)))
             (equal outcome (expression-outcome-stop (stop-out-of-fuel)))))
  :induct (loop-state-induct st fuel)
  :enable (loop-outcome-after endp)
  :expand ((interpret-infinite-loop label block env st fuel)
           (:free (env st fuel)
                  (interpret-block block nil env st fuel))
           (:free (scope env st fuel)
                  (interpret-statement-list (block-statements block)
                                            scope
                                            env
                                            st
                                            fuel))))

(defruled interpret-crate-that-loops
  (implies (natp fuel)
           (equal (interpret-crate *crate-that-loops*
                                   version
                                   edition
                                   overflow-checks
                                   fuel)
                  (expression-outcome-stop (stop-out-of-fuel))))
  :enable (interpret-crate crate-eval-env empty-loop-runs-out-of-fuel)
  :expand ((:free (item vals env st)
                  (interpret-function item vals env st fuel))
           (:free (block env st fuel)
                  (interpret-block block nil env st fuel))
           (:free (stmts scope env st fuel)
                  (interpret-statement-list stmts scope env st fuel))
           (:free (stmt scope env st fuel)
                  (interpret-statement stmt scope env st fuel))
           (:free (expr ext env st fuel)
                  (interpret-expression expr ext env st fuel))))

(defruled crate-that-loops-evaluates-to-nothing
  (not (crate-evaluates-to-p *crate-that-loops*
                             version
                             edition
                             overflow-checks
                             outcome))
  :enable (crate-evaluates-to-p-is-interpret-crate-gives-p
           interpret-crate-gives-p
           interpret-crate-that-loops))
