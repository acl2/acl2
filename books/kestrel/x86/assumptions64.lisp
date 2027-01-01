; Assumptions for 64-bit x86 proofs
;
; Copyright (C) 2016-2019 Kestrel Technology, LLC
; Copyright (C) 2020-2027 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "X")

(include-book "assumptions")
(include-book "readers-and-writers64")
(include-book "read-and-write")
(include-book "read-bytes-and-write-bytes")
(include-book "memory48")
(include-book "kestrel/executable-parsers/parsed-executable-tools" :dir :system)
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
