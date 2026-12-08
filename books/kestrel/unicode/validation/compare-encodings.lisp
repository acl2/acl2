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
; where kind is one of the symbols UTF-16, UTF-32, UTF-16-SCHEME,
; UTF-32-SCHEME and UTF-8, input is a list of code units (for the first two)
; or of bytes (for the others), and scalar-values is what the other
; implementation decodes from the input.  The function decodes the input
; with this library (for the schemes, after deserializing the bytes)
; and counts the cases where the result is the same,
; and prints the others, up to ten of them.
;
; The function write-encodings writes four files in a directory:
; utf-16be.bin, utf-16le.bin, utf-32be.bin and utf-32le.bin,
; with the bytes of all the scalar values, from 0 to #x10FFFF in order,
; encoded and serialized by this library.

(program)

(defun compare-encodings-decode (kind input)
  (case kind
    (utf-16 (utf-16-decode input))
    (utf-32 (utf-32-decode input))
    (utf-16-scheme (utf-16-decode (utf-16-scheme-deserialize input)))
    (utf-32-scheme (utf-32-decode (utf-32-scheme-deserialize input)))
    (utf-8 (utf-8-decode input))
    (otherwise :unknown-kind)))

(defun compare-encodings-cases (cases same different)
  (cond ((endp cases) (mv same different))
        (t (b* ((case (car cases))
                (kind (first case))
                (input (second case))
                (theirs (third case))
                (ours (compare-encodings-decode kind input)))
             (if (equal ours theirs)
                 (compare-encodings-cases (cdr cases) (+ 1 same) different)
               (prog2$
                (and (< different 10)
                     (cw "Different: ~x0 ~x1~%  here ~x2, there ~x3~%"
                         kind input ours theirs))
                (compare-encodings-cases (cdr cases)
                                         same (+ 1 different))))))))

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
