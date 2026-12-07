; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Tests of the encoding forms UTF-16 and UTF-32 and of their encoding schemes
; (books utf-16.lisp, utf-32.lisp and encoding-schemes.lisp),
; and of the UTF-8 decoder with U+FFFD Substitution of Maximal Subparts
; (book utf-8-substitution.lisp).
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
; The fourth part has UTF-8 byte sequences and what the decoder gives:
; the ends of the ranges of the rows of Table 3-7,
; the examples of the text of Section 3.9
; (Definitions D86 and D92, the text of Table 3-7, and Section 3.9.5),
; and the examples of U+FFFD Substitution of Maximal Subparts,
; Tables 3-8 to 3-11.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../encoding-schemes")
(include-book "../utf-8-substitution")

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
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The ends of the ranges of the rows of Table 3-7.

(test (equal (utf-8-decode '(#x00 #x7F)) '(#x0000 #x007F)))
(test (equal (utf-8-decode '(#xC2 #x80 #xDF #xBF)) '(#x0080 #x07FF)))
(test (equal (utf-8-decode '(#xE0 #xA0 #x80 #xE0 #xBF #xBF))
             '(#x0800 #x0FFF)))
(test (equal (utf-8-decode '(#xE1 #x80 #x80 #xEC #xBF #xBF))
             '(#x1000 #xCFFF)))
(test (equal (utf-8-decode '(#xED #x80 #x80 #xED #x9F #xBF))
             '(#xD000 #xD7FF)))
(test (equal (utf-8-decode '(#xEE #x80 #x80 #xEF #xBF #xBF))
             '(#xE000 #xFFFF)))
(test (equal (utf-8-decode '(#xF0 #x90 #x80 #x80 #xF0 #xBF #xBF #xBF))
             '(#x10000 #x3FFFF)))
(test (equal (utf-8-decode '(#xF1 #x80 #x80 #x80 #xF3 #xBF #xBF #xBF))
             '(#x40000 #xFFFFF)))
(test (equal (utf-8-decode '(#xF4 #x80 #x80 #x80 #xF4 #x8F #xBF #xBF))
             '(#x100000 #x10FFFF)))

; The example of Definition D92,
; which is also the one of the UTF-8 encoding scheme, Definition D95.

(test (utf-8-well-formed-p
       '(#x4D #xD0 #xB0 #xE4 #xBA #x8C #xF0 #x90 #x8C #x82)))
(test (equal (utf-8-decode
              '(#x4D #xD0 #xB0 #xE4 #xBA #x8C #xF0 #x90 #x8C #x82))
             '(#x004D #x0430 #x4E8C #x10302)))

; The examples of the text of Table 3-7.

(test (not (utf-8-well-formed-p '(#xC0 #xAF))))
(test (not (utf-8-well-formed-p '(#xE0 #x9F #x80))))
(test (utf-8-well-formed-p '(#xF4 #x80 #x83 #x92)))

; The examples of Definition D86.

(test (utf-8-well-formed-p '(#x41 #xC3 #xB1 #x42)))
(test (equal (utf-8-decode '(#x41 #xC3 #xB1 #x42))
             '(#x0041 #x00F1 #x0042)))
(test (not (utf-8-well-formed-p '(#x41 #xC2 #xC3 #xB1 #x42))))
(test (equal (utf-8-decode '(#x41 #xC2 #xC3 #xB1 #x42))
             '(#x0041 #xFFFD #x00F1 #x0042)))

; The examples of Section 3.9.5:
; the bytes <41 42> after <C2> are not consumed,
; and <F0 80 80> becomes three U+FFFD,
; one of the results that the section allows.

(test (equal (utf-8-decode '(#xC2 #x41 #x42))
             '(#xFFFD #x0041 #x0042)))
(test (equal (utf-8-decode '(#xF0 #x80 #x80 #x41))
             '(#xFFFD #xFFFD #xFFFD #x0041)))

; Tables 3-8, 3-9, 3-10 and 3-11.

(test (equal (utf-8-decode
              '(#xC0 #xAF #xE0 #x80 #xBF #xF0 #x81 #x82 #x41))
             '(#xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD
               #x0041)))
(test (equal (utf-8-decode
              '(#xED #xA0 #x80 #xED #xBF #xBF #xED #xAF #x41))
             '(#xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #xFFFD
               #x0041)))
(test (equal (utf-8-decode
              '(#xF4 #x91 #x92 #x93 #xFF #x41 #x80 #xBF #x42))
             '(#xFFFD #xFFFD #xFFFD #xFFFD #xFFFD #x0041 #xFFFD #xFFFD
               #x0042)))
(test (equal (utf-8-decode
              '(#xE1 #x80 #xE2 #xF0 #x91 #x92 #xF1 #xBF #x41))
             '(#xFFFD #xFFFD #xFFFD #xFFFD #x0041)))
