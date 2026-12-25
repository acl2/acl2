; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../property-classes")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines two functions for the comparison of the code point
; that a name stands for in a regular expression, \p{Name=...}
; (name-value-ranges), with that of Perl.
; The program perl-names.pl of this directory says, for each string
; of a file, whether Perl accepts \p{na=...} with the string,
; and whether the class is the code point that this library gives:
; see that program, and the section "Validation" of ../README.md.

; The first function writes the file of strings.
; The tables of Perl are of an earlier version of Unicode
; than those of this library, so the strings are made from the names
; of the code points that were assigned in that version or before it:
; the function takes that version as a value of Age.
; The code points are
; - those whose names the Unicode Character Database lists one by one;
; - those that have aliases (the property Name_Alias);
; - every 199th code point, for the names that follow a pattern,
;   such as those of the Hangul syllables.
; For each name and each alias of such a code point there are
; four strings:
; - the name;
; - the name in small letters, with underscores for the spaces;
; - the name in small letters, without the spaces;
; - the name without its last character, which is often not a name.
; Each line has the code point that the string stands for here,
; in hexadecimal, or a hyphen-minus if it stands for none
; or for a code point that was assigned later; a tab; and the string.

; The second function compares the entries that the program writes.
; It counts the strings that are the same code point here and there,
; those that are a code point here and that Perl does not accept,
; those that are no code point here and that Perl does not accept
; either; and it prints, up to ten of each,
; those that are a code point here and another set in Perl,
; and those that Perl accepts and that are no code point here.

(program)

; The four strings of a name.

(defun compare-perl-names-variants (name)
  (b* ((lower (coerce (common-lisp::string-downcase name) 'list))
       (length (length name)))
    (list name
          (coerce (acl2::substitute #\_ #\Space lower) 'string)
          (coerce (acl2::remove #\Space lower) 'string)
          (if (< 1 length)
              (acl2::subseq name 0 (1- length))
            name))))

; The names of the aliases of a list.

(defun compare-perl-names-of-aliases (aliases)
  (if (endp aliases)
      nil
    (cons (name-alias->name (car aliases))
          (compare-perl-names-of-aliases (cdr aliases)))))

; The lines of the strings of a list: the code point that each
; stands for, if it is in the ranges, and the string.

(defun compare-perl-names-lines (strings within ver lines)
  (b* (((when (endp strings)) lines)
       (string (car strings))
       ((mv ok ranges) (name-value-ranges string ver))
       (cp (and ok (range->min (car ranges))))
       (hex (if (and cp (code-point-in-ranges-p cp within))
                (code-point-hex cp)
              "-")))
    (compare-perl-names-lines
     (cdr strings) within ver
     (cons (concatenate 'string hex (string #\Tab) string) lines))))

; The lines of the four strings of each name of a list.

(defun compare-perl-names-lines-of-names (names within ver lines)
  (if (endp names)
      lines
    (compare-perl-names-lines-of-names
     (cdr names) within ver
     (compare-perl-names-lines (compare-perl-names-variants (car names))
                               within ver lines))))

; The lines of the names and of the aliases of the code points of a list
; that are in the ranges, before the lines of an accumulator.

(defun compare-perl-names-of-code-points (cps within ver lines)
  (b* (((when (endp cps)) lines)
       (cp (car cps))
       ((unless (code-point-in-ranges-p cp within))
        (compare-perl-names-of-code-points (cdr cps) within ver lines))
       (name (code-point-name cp ver))
       (names (append (and (not (equal name "")) (list name))
                      (compare-perl-names-of-aliases
                       (code-point-name-aliases cp ver))))
       (lines (compare-perl-names-lines-of-names names within ver lines)))
    (compare-perl-names-of-code-points (cdr cps) within ver lines)))

; Every 199th code point from a code point on.

(defun compare-perl-names-sample (cp)
  (declare (xargs :measure (nfix (- #x110000 cp))))
  (if (and (natp cp) (< cp #x110000))
      (cons cp (compare-perl-names-sample (+ cp 199)))
    nil))

(defun compare-perl-names-write-lines (lines channel state)
  (declare (xargs :stobjs state))
  (if (endp lines)
      state
    (pprogn (princ$ (car lines) channel state)
            (newline channel state)
            (compare-perl-names-write-lines (cdr lines) channel state))))

; Write the file of strings.  For example:
;   (write-perl-names "15.0" (version-v16.0.0) "/tmp/names.txt" state)

(defun write-perl-names (age-name ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv found age) (age-with-name age-name (age-versions)))
       ((unless (and found
                     (age<= age (version-age ver))))
        (prog2$ (cw "~x0 is not a version of Unicode up to that of the ~
                     tables.~%"
                    age-name)
                state))
       (within (ranges-intersection (age-at-most-ranges age ver)
                                    (scalar-value-ranges)))
       (cps (acl2::remove-duplicates-equal
             (append (map-key-list (listed-names ver))
                     (map-key-list (name-alias-table ver))
                     (compare-perl-names-sample 0))))
       (lines (reverse
               (compare-perl-names-of-code-points cps within ver nil)))
       ((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (cw "Cannot write ~s0.~%" filename) state))
       (state (compare-perl-names-write-lines lines channel state))
       (state (close-output-channel channel state)))
    (prog2$ (cw "~x0 strings written to ~s1.~%" (len lines) filename)
            state)))

; Compare the entries.  The results are the numbers of strings
; that are the same code point here and there, that are a code point
; here and another set there, that are a code point here and that Perl
; does not accept, that Perl accepts and that are no code point here,
; and that are a code point neither here nor there.

(defun compare-perl-names-entries (entries within ver same different ours
                                           theirs neither)
  (b* (((when (endp entries)) (mv same different ours theirs neither))
       (entry (car entries))
       (string (first entry))
       (result (second entry))
       ((mv ok ranges) (name-value-ranges string ver))
       (cp (and ok (range->min (car ranges))))
       (cp (and cp (code-point-in-ranges-p cp within) cp))
       ((when (and cp (eq result :match)))
        (compare-perl-names-entries (cdr entries) within ver
                                    (1+ same) different ours theirs neither))
       ((when (and cp (eq result :rejected)))
        (prog2$ (and (< ours 10)
                     (cw "A code point here, not accepted there: ~x0 ~
                          (U+~s1).~%"
                         string (code-point-hex cp)))
                (compare-perl-names-entries (cdr entries) within ver
                                            same different (1+ ours) theirs
                                            neither)))
       ((when cp)
        (prog2$ (and (< different 10)
                     (cw "Different: ~x0 is U+~s1 here; there: ~x2.~%"
                         string (code-point-hex cp) result))
                (compare-perl-names-entries (cdr entries) within ver
                                            same (1+ different) ours theirs
                                            neither)))
       ((when (eq result :rejected))
        (compare-perl-names-entries (cdr entries) within ver
                                    same different ours theirs
                                    (1+ neither))))
    (prog2$ (and (< theirs 10)
                 (cw "Accepted there, no code point here: ~x0.~%" string))
            (compare-perl-names-entries (cdr entries) within ver
                                        same different ours (1+ theirs)
                                        neither))))

; Compare the entries of a file.  For example:
;   (compare-perl-names "15.0" (version-v16.0.0) "/tmp/perl-names.lsp"
;                       state)

(defun compare-perl-names (age-name ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv found age) (age-with-name age-name (age-versions)))
       ((unless (and found
                     (age<= age (version-age ver))))
        (prog2$ (cw "~x0 is not a version of Unicode up to that of the ~
                     tables.~%"
                    age-name)
                state))
       (within (ranges-intersection (age-at-most-ranges age ver)
                                    (scalar-value-ranges)))
       ((mv entries state) (acl2::read-file-objects filename state))
       ((unless (and (consp entries)
                     (true-listp entries)))
        (prog2$ (cw "Cannot read the entries from ~s0.~%" filename)
                state))
       ((mv same different ours theirs neither)
        (compare-perl-names-entries entries within ver 0 0 0 0 0))
       (- (cw "~x0 strings: ~x1 are the same code point here and there; ~
               ~x2 are a code point here and another set there; ~x3 are a ~
               code point here and are not accepted there; ~x4 are ~
               accepted there and are no code point here; ~x5 are a code ~
               point neither here nor there.~%"
              (len entries) same different ours theirs neither)))
    state))
