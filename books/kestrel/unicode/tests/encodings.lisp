; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the encoding forms UTF-16 and UTF-32 and of their encoding schemes
; (books utf-16.lisp, utf-32.lisp and encoding-schemes.lisp).
;
; The first part has the code units of the scalar values at the ends
; of the ranges of Table 3-5 of the Unicode Standard,
; and of the code points of Table 3-4.
; The second part has well-formed and ill-formed code unit sequences,
; and what the decoders give for them:
; each isolated surrogate code unit of UTF-16,
; and each code unit of UTF-32 that is not a scalar value,
; becomes one U+FFFD.
; The third part has the byte sequences of Tables 3-12 and 3-13,
; and the byte order marks of the UTF-16 and UTF-32 encoding schemes.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../encoding-schemes")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defmacro test (form)
  `(assert-event ,form))

(defconst *be* (byte-order-big-endian))
(defconst *le* (byte-order-little-endian))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends of the ranges of the two rows of Table 3-5.

(test (equal (utf-16-encode-scalar-value #x0000) '(#x0000)))
(test (equal (utf-16-encode-scalar-value #xD7FF) '(#xD7FF)))
(test (equal (utf-16-encode-scalar-value #xE000) '(#xE000)))
(test (equal (utf-16-encode-scalar-value #xFFFF) '(#xFFFF)))
(test (equal (utf-16-encode-scalar-value #x10000) '(#xD800 #xDC00)))
(test (equal (utf-16-encode-scalar-value #x10FFFF) '(#xDBFF #xDFFF)))

; The code points of Table 3-4.

(test (equal (utf-16-encode-scalar-value #x004D) '(#x004D)))
(test (equal (utf-16-encode-scalar-value #x0430) '(#x0430)))
(test (equal (utf-16-encode-scalar-value #x4E8C) '(#x4E8C)))
(test (equal (utf-16-encode-scalar-value #x10302) '(#xD800 #xDF02)))

(test (equal (utf-32-encode-scalar-value #x004D) '(#x0000004D)))
(test (equal (utf-32-encode-scalar-value #x10302) '(#x00010302)))

; The two halves of a surrogate pair, from the bits of Table 3-5
; and from the computation of most implementations.

(test (equal (utf-16-high-surrogate #x1F600) #xD83D))
(test (equal (utf-16-low-surrogate #x1F600) #xDE00))
(test (equal (acl2::combine-utf-16-surrogates #xD83D #xDE00) #x1F600))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Well-formed and ill-formed UTF-16.

(test (utf-16-well-formed-p nil))
(test (utf-16-well-formed-p '(#x004D #x0430 #x4E8C #xD800 #xDF02)))
(test (utf-16-well-formed-p '(#xFFFE #xFFFF)))
(test (not (utf-16-well-formed-p '(#xD800))))
(test (not (utf-16-well-formed-p '(#xDC00))))
(test (not (utf-16-well-formed-p '(#xDC00 #xD800))))
(test (not (utf-16-well-formed-p '(#xD800 #x0041 #xDC00))))
(test (not (utf-16-well-formed-p '(#xD800 #xD800 #xDC00))))

(test (equal (utf-16-decode '(#x004D #x0430 #x4E8C #xD800 #xDF02))
             '(#x004D #x0430 #x4E8C #x10302)))
(test (equal (utf-16-decode '(#xD800 #x0041 #xDC00 #xD800))
             '(#xFFFD #x0041 #xFFFD #xFFFD)))
(test (equal (utf-16-decode '(#xDC00 #xD800 #xDC00))
             '(#xFFFD #x10000)))
(test (equal (utf-16-decode '(#xD800 #xD800 #xDC00))
             '(#xFFFD #x10000)))
(test (equal (utf-16-decode '(#xDBFF #xDFFF #xDBFF))
             '(#x10FFFF #xFFFD)))

; Well-formed and ill-formed UTF-32.

(test (utf-32-well-formed-p '(#x0000004D #x00000430 #x00004E8C #x00010302)))
(test (not (utf-32-well-formed-p '(#x0000D800))))
(test (not (utf-32-well-formed-p '(#x0000DFFF))))
(test (not (utf-32-well-formed-p '(#x00110000))))
(test (not (utf-32-well-formed-p '(#xFFFFFFFF))))

(test (equal (utf-32-decode '(#x0000004D #x0000D800 #x00110000 #x0010FFFF))
             '(#x004D #xFFFD #xFFFD #x10FFFF)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rows of Table 3-12.

(test (equal (utf-16-serialize '(#x004D) *be*) '(#x00 #x4D)))
(test (equal (utf-16-serialize '(#x004D) *le*) '(#x4D #x00)))
(test (equal (utf-16-serialize '(#x0430) *be*) '(#x04 #x30)))
(test (equal (utf-16-serialize '(#x0430) *le*) '(#x30 #x04)))
(test (equal (utf-16-serialize '(#x4E8C) *be*) '(#x4E #x8C)))
(test (equal (utf-16-serialize '(#x4E8C) *le*) '(#x8C #x4E)))
(test (equal (utf-16-serialize '(#xD800 #xDF02) *be*) '(#xD8 #x00 #xDF #x02)))
(test (equal (utf-16-serialize '(#xD800 #xDF02) *le*) '(#x00 #xD8 #x02 #xDF)))

(test (equal (utf-16-scheme-deserialize '(#xFE #xFF #x00 #x4D)) '(#x004D)))
(test (equal (utf-16-scheme-deserialize '(#xFF #xFE #x4D #x00)) '(#x004D)))
(test (equal (utf-16-scheme-deserialize '(#x00 #x4D)) '(#x004D)))
(test (equal (utf-16-scheme-deserialize '(#xFE #xFF #xD8 #x00 #xDF #x02))
             '(#xD800 #xDF02)))
(test (equal (utf-16-scheme-deserialize '(#xFF #xFE #x00 #xD8 #x02 #xDF))
             '(#xD800 #xDF02)))
(test (equal (utf-16-scheme-deserialize '(#xD8 #x00 #xDF #x02))
             '(#xD800 #xDF02)))

; The rows of Table 3-13.

(test (equal (utf-32-serialize '(#x0000004D) *be*) '(#x00 #x00 #x00 #x4D)))
(test (equal (utf-32-serialize '(#x0000004D) *le*) '(#x4D #x00 #x00 #x00)))
(test (equal (utf-32-serialize '(#x00000430) *be*) '(#x00 #x00 #x04 #x30)))
(test (equal (utf-32-serialize '(#x00000430) *le*) '(#x30 #x04 #x00 #x00)))
(test (equal (utf-32-serialize '(#x00004E8C) *be*) '(#x00 #x00 #x4E #x8C)))
(test (equal (utf-32-serialize '(#x00004E8C) *le*) '(#x8C #x4E #x00 #x00)))
(test (equal (utf-32-serialize '(#x00010302) *be*) '(#x00 #x01 #x03 #x02)))
(test (equal (utf-32-serialize '(#x00010302) *le*) '(#x02 #x03 #x01 #x00)))

(test (equal (utf-32-scheme-deserialize
              '(#x00 #x00 #xFE #xFF #x00 #x01 #x03 #x02))
             '(#x00010302)))
(test (equal (utf-32-scheme-deserialize
              '(#xFF #xFE #x00 #x00 #x02 #x03 #x01 #x00))
             '(#x00010302)))
(test (equal (utf-32-scheme-deserialize '(#x00 #x01 #x03 #x02))
             '(#x00010302)))

; Bytes after the last whole code unit are ignored.

(test (equal (utf-16-deserialize '(#x00 #x4D #x00) *be*) '(#x004D)))
(test (equal (utf-32-deserialize '(#x00 #x00 #x00 #x4D #x00 #x00 #x00) *be*)
             '(#x0000004D)))

; Serializing without a byte order mark does not come back
; when the first code unit looks like one.

(test (equal (utf-16-scheme-deserialize
              (utf-16-serialize '(#xFEFF #x004D) *be*))
             '(#x004D)))
(test (equal (utf-16-scheme-deserialize
              (utf-16-serialize '(#xFFFE #x004D) *be*))
             '(#x4D00)))
