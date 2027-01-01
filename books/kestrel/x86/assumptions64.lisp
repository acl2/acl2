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

;; Returns a list of terms
(defund make-standard-state-assumptions-64-fn (state-var)
  (declare (xargs :guard (symbolp state-var)))
  `((standard-state-assumption ,state-var)
     (equal (64-bit-modep ,state-var) t)
     ;; Alignment checking is turned off:
     (not (alignment-checking-enabled-p ,state-var))

     ;; The RSP is 8-byte aligned (TODO: check with Shilpi):
     ;; This may not be respected by malware.
     ;; TODO: Try without this
     (equal 0 (bvchop 3 (rgfi *rsp* ,state-var)))

     ;; The return address must be canonical because we will transfer
     ;; control to that address when doing the return:
     (canonical-address-p (logext 64 (read 8 (rgfi *rsp* ,state-var) ,state-var)))

     ;; The stack slot contaning the return address must be canonical
     ;; because the stack pointer returns here when we pop the saved
     ;; RBP:
     (canonical-address-p (rgfi *rsp* ,state-var))

     ;; The stack slot 'below' the return address must be canonical
     ;; because the stack pointer returns here when we do the return:
     (canonical-address-p (+ 8 (rgfi *rsp* ,state-var)))))

(defmacro make-standard-state-assumptions-64 (state-var)
  `(and ,@(make-standard-state-assumptions-64-fn state-var)))

;; NOTE: Some of these conjuncts (e.g., stack pointer alignment) are
;; conventions that may not be respected by malware!
(defun standard-state-assumption-64 (x86)
  (declare (xargs :stobjs x86))
  (make-standard-state-assumptions-64 x86))

;; todo: move (calls x86isa::cpuid-flag, which is non-executable):
(in-theory (disable (:e feature-flag)))

;TODO: Show that there is a state that satisfies these assumptions
;TODO: Use this more
;TODO: Test this on a program which uses more than 1 stack slot
