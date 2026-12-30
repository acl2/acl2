; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../program-runs")

(include-book "std/testing/assert-bang" :dir :system)

; Tests of the theorem of type soundness:
; crates whose runs end in each of the ways that it allows,
; and for each of its hypotheses a crate that has only the others,
; whose run gets stuck.
; Those crates are elaborated ones.
; Then tests of the runs of programs from their source texts.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun crate-of-string (string)
  (b* ((parsed (rust$::parse-utf-8-string string
                                          (edition-2021)
                                          (version-1.87.0)
                                          "test"))
       ((unless (rust$::parsed-unitp parsed)) nil)
       ((mv erp crate) (resolve-crate (rust$::parsed-unit->crate parsed))))
    (and (not erp) crate)))

; The hypotheses that hold, and the outcome of the run of the adjusted crate.

(defun hypotheses-and-outcome (string fuel)
  (b* ((crate (crate-of-string string))
       ((unless crate) :no-crate)
       ((mv erp typings) (check-crate crate))
       (outcome (interpret-crate (crate-adjust crate typings)
                                 (version-1.87.0)
                                 (edition-2021)
                                 t
                                 fuel)))
    (list (not erp)
          (and (not erp)
               (not (check-crate-patterns crate typings)))
          (b* ((sigs (crate-signatures crate)))
            (and (not (fty::reserrp sigs))
                 (main-function-valid-p sigs)))
          (outcome-of-run-p outcome)
          (expression-outcome-case outcome
                                   :value :value
                                   :stop (stop-kind outcome.stop)))))

(defmacro test-sound (string outcome &key (fuel '100))
  `(assert! (equal (hypotheses-and-outcome ,string ,fuel)
                   '(t t t t ,outcome))))

(test-sound "fn main() {}" :value)

(test-sound
 "fn f(r: &mut u8) { *r += 1u8; }
  fn main() { let mut a: u8 = 254u8; f(&mut a); let b: &u8 = &&a; }"
 :value)

(test-sound
 "fn main() { let a: u8 = 255u8; a + 1u8; }"
 :panic)

(test-sound
 "fn main() -> ! { loop {} }"
 :out-of-fuel)

; The borrow checker rejects this crate, and typing does not.

(test-sound
 "fn main() {
    let mut r: &u8 = &1u8;
    { let a: u8 = 2u8; r = &a; }
    let b: u8 = *r;
  }"
 :undefined)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Without typings, with patterns that are not valid, and without a main.

(assert! (equal (hypotheses-and-outcome "fn main() { if 1u8 {} }" 100)
                '(nil nil t nil :stuck)))

(assert! (equal (hypotheses-and-outcome
                 "fn main() { match 1u8 { 2u8 => {} } }"
                 100)
                '(t nil t nil :stuck)))

(assert! (equal (hypotheses-and-outcome
                 "#![crate_type = \"lib\"] fn f() {}"
                 100)
                '(t t nil nil :stuck)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Runs from source texts: the way in which the run ends,
; or the keyword of the error of the step that rejects the program.

(defun run-of-string (string fuel)
  (b* (((mv erp outcome) (run-program (acl2::string=>nats string)
                                      (version-1.87.0)
                                      (edition-2021)
                                      t
                                      fuel))
       ((when erp) (car erp)))
    (expression-outcome-case outcome
                             :value outcome.value
                             :stop (stop-kind outcome.stop))))

(defmacro test-run (string result &key (fuel '100))
  `(assert! (equal (run-of-string ,string ,fuel) ,result)))

; Here the elaborator writes the types of the literals and of the lets.

(test-run
 "fn f(r: &mut u8) { *r += 1; }
  fn main() { let mut a = 254; f(&mut a); let b: &u8 = &&a; }"
 (val-unit))

(test-run "fn main() { let a: u8 = 255; a + 1; }" :panic)

(test-run "fn main() { loop {} }" :out-of-fuel)

(test-run
 "fn main() { let mut r = &1; { let a = 2; r = &a; } let b: u8 = *r; }"
 :undefined)

; The parser, the predicate of R0, name resolution,
; the elaborator, and the checker of patterns reject these, in this order,
; and the last one is a library.

(test-run "fn main() { let a = ; }" :syntax)

(test-run "fn f<T>(x: T) {} fn main() {}" :outside-r0)

(test-run "fn main() { a; }" :invalid)

(test-run "fn main() { let a: u8 = true; }" :invalid)

(test-run "fn main() { match 1 { 2 => {} } }" :invalid)

(test-run "#![crate_type = \"lib\"] fn f() {}" :no-main)
