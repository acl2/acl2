; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../purity")

(include-book "std/testing/assert-bang" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A variable is pure; __builtin_va_arg is not, since it advances its list.

(assert!
  (expr-purep (make-expr-ident :ident (ident "ap") :info nil)))

(assert!
  (not (expr-purep
         (make-expr-va-arg
           :list (make-expr-ident :ident (ident "ap") :info nil)
           :type (make-tyname
                   :specquals (list (spec/qual-typespec (type-spec-int))))))))
