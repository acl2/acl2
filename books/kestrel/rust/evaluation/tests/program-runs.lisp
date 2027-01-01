; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../program-runs")

; Examples of theorems about the undefined behavior of a program.
; Each is about the program as a source text.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The reference r outlives x, and is read after the storage of x has ended.
; The borrow checker of rustc rejects this program (error E0597).

(defconst *dangling-program*
  (acl2::string=>nats
   "fn main() {
        let mut r = &1u8;
        {
            let x = 5u8;
            r = &x;
        }
        let _y = *r;
    }"))

(defrule dangling-program-has-undefined-behavior
  (program-has-undefined-behavior-p *dangling-program*
                                    (version-1.100.0)
                                    (edition-2021)
                                    t)
  :use (:instance program-has-undefined-behavior-p-in-terms-of-run
                  (bytes *dangling-program*)
                  (version (version-1.100.0))
                  (edition (edition-2021))
                  (overflow-checks t)
                  (fuel 100)))

;;;;;;;;;;;;;;;;;;;;

; Here r is read while x is live.

(defconst *live-reference-program*
  (acl2::string=>nats
   "fn main() {
        let x = 5u8;
        let r = &x;
        let _y = *r;
    }"))

(defrule live-reference-program-has-no-undefined-behavior
  (not (program-has-undefined-behavior-p *live-reference-program*
                                         (version-1.100.0)
                                         (edition-2021)
                                         t))
  :use (:instance program-has-undefined-behavior-p-in-terms-of-run
                  (bytes *live-reference-program*)
                  (version (version-1.100.0))
                  (edition (edition-2021))
                  (overflow-checks t)
                  (fuel 100)))
