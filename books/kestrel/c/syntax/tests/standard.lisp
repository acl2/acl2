; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../standard")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; _Complex is standard; __complex and __complex__ are not.

(assert!
  (decl-spec-standardp
    (decl-spec-typespec (type-spec-complex (keyword-uscores-none)))))

(assert!
  (not (decl-spec-standardp
         (decl-spec-typespec (type-spec-complex (keyword-uscores-start))))))

(assert!
  (not (decl-spec-standardp
         (decl-spec-typespec (type-spec-complex (keyword-uscores-both))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; _Thread_local is standard; __thread is not.

(assert!
  (decl-spec-standardp
    (decl-spec-stoclass (stor-spec-thread-local t))))

(assert!
  (not (decl-spec-standardp
         (decl-spec-stoclass (stor-spec-thread)))))
