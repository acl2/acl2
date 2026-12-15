; Copyright (C) 2025 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "std/portcullis" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defpkg "INTERVAL"
  (append '(define-sk
            defxdoc
            defxdoc+
            number-equiv
            rational-equiv
            rational-fix
            )
          (set-difference-eq
            *std-pkg-symbols*
            #!STD'(*
                   +
                   -
                   /
                   associativity-of-*
                   associativity-of-+
                   binary-*
                   binary-+
                   boundp
                   ceiling
                   commutativity-of-*
                   commutativity-of-+
                   emptyp
                   fix
                   floor
                   get
                   in
                   intersect
                   open
                   truncate
                   unary--
                   unary-/
                   ))))
