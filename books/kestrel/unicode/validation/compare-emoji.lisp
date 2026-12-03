; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../emoji-sequences")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the RGI emoji sets of this
; library (see emoji-sequences.lisp) with those of another implementation,
; read from a file.  The script icu-emoji.py writes such a file with the
; ICU library: see the section "Validation" of ../README.md.
;
; The file has one object, a list of entries of the form
;
;   (name string1 string2 ...)
;
; where name is the name of a property of strings of UTS #51, as a string,
; and each string is a list of code points.  For each property, the
; function checks that each string of the other implementation is in the
; set of this library, and that the two sets have the same number of
; strings; the strings of a set are all different, so the sets are then
; the same.

(program)

(defun compare-emoji-member-p (name cps ver)
  (cond ((equal name "Basic_Emoji") (basic-emoji-p cps ver))
        ((equal name "Emoji_Keycap_Sequence")
         (and (member-equal cps (emoji-keycap-sequences ver)) t))
        ((equal name "RGI_Emoji_Modifier_Sequence")
         (rgi-emoji-modifier-sequence-p cps ver))
        ((equal name "RGI_Emoji_Flag_Sequence")
         (rgi-emoji-flag-sequence-p cps ver))
        ((equal name "RGI_Emoji_Tag_Sequence")
         (rgi-emoji-tag-sequence-p cps ver))
        ((equal name "RGI_Emoji_ZWJ_Sequence")
         (rgi-emoji-zwj-sequence-p cps ver))
        ((equal name "RGI_Emoji") (rgi-emoji-p cps ver))
        (t (er hard? 'compare-emoji "Unknown property ~x0." name))))

(defun compare-emoji-size (name ver)
  (b* ((basic (+ (range-list-size (basic-emoji-character-ranges ver))
                 (len (basic-emoji-sequences ver))))
       (keycap (len (emoji-keycap-sequences ver)))
       (modifier (len (rgi-emoji-modifier-sequences ver)))
       (flag (len (rgi-emoji-flag-sequences ver)))
       (tag (len (rgi-emoji-tag-sequences ver)))
       (zwj (len (rgi-emoji-zwj-sequences ver))))
    (cond ((equal name "Basic_Emoji") basic)
          ((equal name "Emoji_Keycap_Sequence") keycap)
          ((equal name "RGI_Emoji_Modifier_Sequence") modifier)
          ((equal name "RGI_Emoji_Flag_Sequence") flag)
          ((equal name "RGI_Emoji_Tag_Sequence") tag)
          ((equal name "RGI_Emoji_ZWJ_Sequence") zwj)
          (t (+ basic keycap modifier flag tag zwj)))))

(defun compare-emoji-strings (name strings ver missing)
  (cond ((endp strings) missing)
        ((compare-emoji-member-p name (car strings) ver)
         (compare-emoji-strings name (cdr strings) ver missing))
        (t (prog2$ (and (< missing 10)
                        (cw "~s0: not here: ~x1~%" name (car strings)))
                   (compare-emoji-strings name (cdr strings) ver
                                          (+ 1 missing))))))

(defun compare-emoji-entries (entries ver ok)
  (if (endp entries)
      ok
    (b* ((name (car (car entries)))
         (strings (cdr (car entries)))
         (missing (compare-emoji-strings name strings ver 0))
         (size (compare-emoji-size name ver))
         (same (and (equal missing 0)
                    (equal size (len strings)))))
      (prog2$ (cw "~s0: ~x1 strings there, ~x2 here, ~x3 not here: ~s4~%"
                  name (len strings) size missing
                  (if same "the same" "DIFFERENT"))
              (compare-emoji-entries (cdr entries) ver (and ok same))))))

; Compare the sets of a file.  For example:
;   (compare-emoji (version-v16.0.0) "/tmp/emoji-16.lsp" state)

(defun compare-emoji (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-emoji "Cannot read ~x0." filename)
                state))
       (ok (compare-emoji-entries (car objects) ver t)))
    (prog2$ (cw (if ok
                    "All the sets are the same.~%"
                  "Some sets are DIFFERENT.~%"))
            state)))
