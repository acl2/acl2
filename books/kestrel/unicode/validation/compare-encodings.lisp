; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../encoding-schemes")
(include-book "../utf-8-substitution")
(include-book "../cesu-8")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines two functions for the comparison of
; the encoders and decoders of UTF-16 and UTF-32 of this library,
; and of its UTF-8 decoder, with those of another implementation;
; the script python-encodings.py does the other half with Python's codecs:
; see the section "Validation" of ../README.md.
;
; The function compare-encodings reads a file of cases,
; which is one object, a list of cases of the form
;
;   (kind input scalar-values)
;
; or
;
;   (kind input scalar-values offset length)
;
; where kind is one of the symbols UTF-16, UTF-32, UTF-16-SCHEME,
; UTF-32-SCHEME and UTF-8, input is a list of code units (for the first two)
; or of bytes (for the others), and scalar-values is what the other
; implementation decodes from the input.  The function decodes the input
; with this library (for the schemes, after deserializing the bytes).
; The second form, for the kinds UTF-16, UTF-32 and UTF-8, also has what
; the other implementation says of the first error in the input:
; its offset and the length of the maximal subpart there,
; or the length of the input and 0 if there is no error.
; The length may be NIL where the input ends
; before a row of Table 3-7 of the Unicode Standard that it starts,
; as the standard library of Rust says.
; The function compares them with utf-8-error-offset,
; utf-16-error-offset or utf-32-error-offset,
; and with the length of the maximal subpart that
; utf-8-maximal-subpart-length-when-unconvertible-p and the corresponding
; theorems of UTF-16 and UTF-32 give.
; A case of the kind UTF-8-BOUNDARIES has the form
;
;   (UTF-8-BOUNDARIES input offsets)
;
; where input is a list of bytes, well-formed in UTF-8, and offsets is
; the list of the offsets, from 0 to one more than the length of the input,
; that the other implementation says are code point boundaries.
; The function compares them with those of utf-8-code-point-boundary-p.
; The cases of the kinds CESU-8-ENCODE and CESU-8-DECODE,
; which the program in the directory rust-cesu8 writes
; with the Rust crate cesu8, have the forms
;
;   (CESU-8-ENCODE scalar-values bytes)
;   (CESU-8-DECODE bytes result)
;
; where result is (T scalar-values) if the other implementation decodes
; the bytes as CESU-8, and (NIL NIL) if it does not.
; The function compares them with cesu-8-encode and cesu-8-decode.
; The function counts the cases where everything is the same,
; and prints the others, up to ten of them.
;
; The function write-encodings writes four files in a directory:
; utf-16be.bin, utf-16le.bin, utf-32be.bin and utf-32le.bin,
; with the bytes of all the scalar values, from 0 to #x10FFFF in order,
; encoded and serialized by this library.

(program)

; The code point boundaries of a UTF-8 byte sequence,
; among the offsets from a given one to one more than its length.

(defun compare-encodings-boundaries (offset input)
  (cond ((> offset (+ 1 (len input))) nil)
        ((utf-8-code-point-boundary-p offset input)
         (cons offset (compare-encodings-boundaries (+ 1 offset) input)))
        (t (compare-encodings-boundaries (+ 1 offset) input))))

(defun compare-encodings-decode (kind input)
  (case kind
    (utf-8-boundaries (compare-encodings-boundaries 0 input))
    (cesu-8-encode (cesu-8-encode input))
    (cesu-8-decode (mv-let (ok svs) (cesu-8-decode input)
                     (if ok (list t svs) (list nil nil))))
    (utf-16 (utf-16-decode input))
    (utf-32 (utf-32-decode input))
    (utf-16-scheme (utf-16-decode (utf-16-scheme-deserialize input)))
    (utf-32-scheme (utf-32-decode (utf-32-scheme-deserialize input)))
    (utf-8 (utf-8-decode input))
    (otherwise :unknown-kind)))

; The first error of the input: its offset, the length of the maximal
; subpart there (or the length of the input and 0), and whether the input
; ends before a row of Table 3-7 that the maximal subpart starts.

(defun compare-encodings-first-error (kind input)
  (b* ((offset (case kind
                 (utf-16 (utf-16-error-offset input))
                 (utf-32 (utf-32-error-offset input))
                 (otherwise (utf-8-error-offset input))))
       ((when (eql offset (len input))) (mv offset 0 nil))
       ((unless (eq kind 'utf-8)) (mv offset 1 nil))
       (rest (nthcdr offset input))
       (length (utf-8-matched-length rest)))
    (mv offset
        length
        (and (eql (+ offset length) (len input))
             (< length (utf-8-row-length (car rest)))))))

(defun compare-encodings-error-ok (case)
  (b* (((unless (consp (cdddr case))) t)
       ((mv offset length truncated)
        (compare-encodings-first-error (first case) (second case))))
    (and (equal (fourth case) offset)
         (if (fifth case)
             (equal (fifth case) length)
           truncated))))

(defun compare-encodings-cases (cases same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (kind (first case))
                (input (second case))
                (theirs (third case))
                (ours (compare-encodings-decode kind input)))
             (if (and (equal ours theirs)
                      (compare-encodings-error-ok case))
                 (compare-encodings-cases (cdr cases) (+ 1 same) different)
               (b* (((mv offset length truncated)
                     (if (consp (cdddr case))
                         (compare-encodings-first-error kind input)
                       (mv nil nil nil))))
                 (prog2$
                  (and (< different 10)
                       (cw "Different: ~x0 ~x1~%  here ~x2 ~x3 ~x4 ~x5, ~
                            there ~x6 ~x7 ~x8~%"
                           kind input ours offset length truncated
                           theirs (fourth case) (fifth case)))
                  (compare-encodings-cases (cdr cases)
                                           same (+ 1 different)))))))))

; Compare the cases of a file.  For example:
;   (compare-encodings "/tmp/encodings.lsp" state)

(defun compare-encodings (filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-encodings "Cannot read ~x0." filename)
                state))
       ((mv same different)
        (compare-encodings-cases (car objects) 0 0)))
    (prog2$ (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
                (+ same different) same different)
            state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun compare-encodings-write-bytes (bytes channel state)
  (declare (xargs :stobjs state))
  (if (endp bytes)
      state
    (let ((state (write-byte$ (car bytes) channel state)))
      (compare-encodings-write-bytes (cdr bytes) channel state))))

(defun compare-encodings-write-file (filename bytes state)
  (declare (xargs :stobjs state))
  (mv-let (channel state)
    (open-output-channel filename :byte state)
    (if (not channel)
        (prog2$ (er hard? 'write-encodings "Cannot open ~x0." filename)
                state)
      (let* ((state (compare-encodings-write-bytes bytes channel state))
             (state (close-output-channel channel state)))
        (prog2$ (cw "Wrote ~x0 bytes to ~s1.~%" (len bytes) filename)
                state)))))

; Write the four files in a directory.  For example:
;   (write-encodings "/tmp" state)

(defun write-encodings (directory state)
  (declare (xargs :stobjs state))
  (b* ((svs (append (integers-from-to 0 #xD7FF)
                    (integers-from-to #xE000 #x10FFFF)))
       (units16 (utf-16-encode svs))
       (units32 (utf-32-encode svs))
       (state (compare-encodings-write-file
               (concatenate 'string directory "/utf-16be.bin")
               (utf-16-serialize units16 (byte-order-big-endian))
               state))
       (state (compare-encodings-write-file
               (concatenate 'string directory "/utf-16le.bin")
               (utf-16-serialize units16 (byte-order-little-endian))
               state))
       (state (compare-encodings-write-file
               (concatenate 'string directory "/utf-32be.bin")
               (utf-32-serialize units32 (byte-order-big-endian))
               state))
       (state (compare-encodings-write-file
               (concatenate 'string directory "/utf-32le.bin")
               (utf-32-serialize units32 (byte-order-little-endian))
               state)))
    state))
