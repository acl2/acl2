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

; This book defines two functions for the comparison of the code points
; that the names of properties and of their values stand for
; in a regular expression (property-name-ranges and property-value-ranges)
; with those of the Rust crate regex.
; The program regex-properties of the directory rust-regex writes,
; for each name, whether the crate accepts it and the scalar values
; that it matches: see that program for the form of its output,
; and the section "Validation" of ../README.md.
;
; The first function writes a file of names for that program:
; - every alias of every property of PropertyAliases.txt;
; - every alias of every value of General_Category and of Script,
;   which can be written without the name of the property;
; - for every property with values in PropertyValueAliases.txt,
;   its short name with every alias of every value,
;   and its long name with the long name of every value;
; - the same for Script_Extensions, with the values of Script.
;
; The second function compares the entries that the program writes.
; For a name that the crate and this library both accept,
; the ranges of the crate, put in normal form, must be the ranges of
; this library without the surrogates, which a text of the crate
; cannot have.  The function counts the names that are the same
; and prints the others, up to ten of them.  It also counts
; - the names that the crate accepts and this library does not,
;   and prints them;
; - the names that this library accepts and the crate does not:
;   those of a binary property with a value are counted,
;   and the others are counted for each property,
;   with the names that are alone counted apart;
; - the names that neither accepts.
;
; A second function for names, write-numeric-value-names, writes the
; names of the values of Numeric_Value, which are numbers.

; A third function compares in the same way the entries that the program
; perl-properties.pl of this directory writes for Perl.
; The tables of Perl are of an earlier version of Unicode
; than those of this library,
; so only the code points that were assigned in that version or before it
; are compared: the function takes that version as a value of Age.

(program)

; The lines of the file of names: a name alone,
; or the name of a property, a tab and the name of a value.

(defun compare-regex-properties-pair (name value)
  (concatenate 'string name (string #\Tab) value))

(defun compare-regex-properties-pairs (name values)
  (if (endp values)
      nil
    (cons (compare-regex-properties-pair name (car values))
          (compare-regex-properties-pairs name (cdr values)))))

; For the lines of the values of a property: every alias of every value.

(defun compare-regex-properties-all-aliases (lines)
  (if (endp lines)
      nil
    (append (car lines)
            (compare-regex-properties-all-aliases (cdr lines)))))

(defun compare-regex-properties-long-pairs (short long lines)
  (if (endp lines)
      nil
    (cons (compare-regex-properties-pair
           long (property-value-long-name short (car lines)))
          (compare-regex-properties-long-pairs short long (cdr lines)))))

(defun compare-regex-properties-of-properties (lines ver)
  (b* (((when (endp lines)) nil)
       (line (car lines))
       (short (first line))
       (long (second line))
       (values (property-values short ver)))
    (append line
            (compare-regex-properties-pairs
             short (compare-regex-properties-all-aliases values))
            (compare-regex-properties-long-pairs short long values)
            (compare-regex-properties-of-properties (cdr lines) ver))))

(defun compare-regex-properties-names (ver)
  (b* ((scripts (property-values "sc" ver)))
    (append (compare-regex-properties-all-aliases (property-values "gc" ver))
            (compare-regex-properties-all-aliases scripts)
            (compare-regex-properties-of-properties
             (property-alias-lines ver) ver)
            (compare-regex-properties-pairs
             "scx" (compare-regex-properties-all-aliases scripts))
            (compare-regex-properties-long-pairs
             "sc" "Script_Extensions" scripts))))

(defun compare-regex-properties-write-lines (lines channel state)
  (declare (xargs :stobjs state))
  (if (endp lines)
      state
    (pprogn (princ$ (car lines) channel state)
            (newline channel state)
            (compare-regex-properties-write-lines (cdr lines)
                                                  channel state))))

; Write the file of names.  For example:
;   (write-regex-property-names (version-v16.0.0) "/tmp/names.txt" state)

(defun write-regex-property-names (ver filename state)
  (declare (xargs :stobjs state))
  (b* ((lines (compare-regex-properties-names ver))
       ((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (cw "Cannot write ~s0.~%" filename) state))
       (state (compare-regex-properties-write-lines lines channel state))
       (state (close-output-channel channel state)))
    (prog2$ (cw "~x0 names written to ~s1.~%" (len lines) filename)
            state)))

; The numbers that are the Numeric_Value of the code points of a list,
; each once, before those of an accumulator.

(defun compare-regex-properties-numeric-values (cps ver values)
  (b* (((when (endp cps)) values)
       (value (code-point-numeric-value (car cps) ver)))
    (compare-regex-properties-numeric-values
     (cdr cps) ver
     (if (member-equal value values) values (cons value values)))))

; The lines of the values of Numeric_Value, which has no values in
; PropertyValueAliases.txt: the name nv with each number, written as an
; integer or as a fraction in lowest terms.

(defun compare-regex-properties-numerals (values)
  (if (endp values)
      nil
    (cons (compare-regex-properties-pair
           "nv" (coerce (explode-atom (car values) 10) 'string))
          (compare-regex-properties-numerals (cdr values)))))

; Write a file of names for Numeric_Value: the name nv with NaN and with
; each number that is the value of a code point.  For example:
;   (write-numeric-value-names (version-v16.0.0) "/tmp/nv-names.txt" state)

(defun write-numeric-value-names (ver filename state)
  (declare (xargs :stobjs state))
  (b* ((values (compare-regex-properties-numeric-values
                (map-key-list (numeric-values ver)) ver nil))
       (lines (cons (compare-regex-properties-pair "nv" "NaN")
                    (compare-regex-properties-numerals (reverse values))))
       ((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (cw "Cannot write ~s0.~%" filename) state))
       (state (compare-regex-properties-write-lines lines channel state))
       (state (close-output-channel channel state)))
    (prog2$ (cw "~x0 names written to ~s1.~%" (len lines) filename)
            state)))

; The ranges of an entry of the crate, in normal form.

(defun compare-regex-properties-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (car (car pairs)) (cdr (car pairs)))
          (compare-regex-properties-ranges (cdr pairs)))))

; What this library gives for a name: the ranges are those of the code
; points that are compared, which are the scalar values, or the scalar
; values that were assigned in an earlier version.

(defun compare-regex-properties-ours (name value within ver)
  (b* (((mv ok ranges) (if value
                           (property-value-ranges name value ver)
                         (property-name-ranges name ver))))
    (mv ok (ranges-intersection ranges within))))

; A name as it is printed: the name alone, or the name and the value.

(defun compare-regex-properties-printed (name value)
  (if value (list name value) name))

; Check if an entry is a binary property with a value.

(defun compare-regex-properties-binary-with-value-p (name value ver)
  (and value
       (mv-let (ok ranges)
           (binary-property-ranges (property-short-name name ver) ver)
         (declare (ignore ranges))
         ok)))

; Add one to the count of a key in a list of keys with their counts.

(defun compare-regex-properties-count (key counts)
  (cond ((endp counts) (list (cons key 1)))
        ((equal (car (car counts)) key)
         (cons (cons key (1+ (cdr (car counts)))) (cdr counts)))
        (t (cons (car counts)
                 (compare-regex-properties-count key (cdr counts))))))

; The key under which a name that only this library accepts is counted:
; the short name of its property, or :alone for a name without a value.

(defun compare-regex-properties-key (name value ver)
  (if value (property-short-name name ver) :alone))

; Compare the entries.  The results are the number of names that both
; accept with the same ranges and with different ranges, the names that
; only the crate accepts, in the reverse of the order of the entries,
; the number of binary properties with a value that only this library
; accepts, the counts of the other names that only this library accepts,
; and the number of names that neither accepts.

(defun compare-regex-properties-entries (entries within ver same different
                                                 theirs binary ours neither)
  (b* (((when (endp entries))
        (mv same different theirs binary ours neither))
       (entry (car entries))
       (name (first entry))
       (value (second entry))
       (rejected (equal (cddr entry) '(:rejected)))
       ((mv ok ranges)
        (compare-regex-properties-ours name value within ver))
       (printed (compare-regex-properties-printed name value))
       ((when (and rejected (not ok)))
        (compare-regex-properties-entries
         (cdr entries) within ver same different theirs binary ours
         (1+ neither)))
       ((when (and rejected
                   (compare-regex-properties-binary-with-value-p
                    name value ver)))
        (compare-regex-properties-entries
         (cdr entries) within ver same different theirs (1+ binary) ours
         neither))
       ((when rejected)
        (compare-regex-properties-entries
         (cdr entries) within ver same different theirs binary
         (compare-regex-properties-count
          (compare-regex-properties-key name value ver) ours)
         neither))
       ((unless ok)
        (compare-regex-properties-entries
         (cdr entries) within ver same different (cons printed theirs)
         binary ours neither))
       (their-ranges (ranges-intersection
                      (compare-regex-properties-ranges (cddr entry))
                      within))
       ((when (equal their-ranges ranges))
        (compare-regex-properties-entries
         (cdr entries) within ver (1+ same) different theirs binary ours
         neither))
       (- (and (< different 10)
               (cw "Different: ~x0: ~x1 ranges there, ~x2 here; there and ~
                    not here: ~x3; here and not there: ~x4.~%"
                   printed (len their-ranges) (len ranges)
                   (take 3 (ranges-difference their-ranges ranges))
                   (take 3 (ranges-difference ranges their-ranges))))))
    (compare-regex-properties-entries
     (cdr entries) within ver same (1+ different) theirs binary ours
     neither)))

; The sum of the counts.

(defun compare-regex-properties-total (counts)
  (if (endp counts)
      0
    (+ (cdr (car counts))
       (compare-regex-properties-total (cdr counts)))))

; Compare the entries of a file, on the code points of a list of ranges.

(defun compare-regex-properties-within (within ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv entries state) (acl2::read-file-objects filename state))
       ((unless (and (consp entries)
                     (true-listp entries)))
        (prog2$ (cw "Cannot read the entries from ~s0.~%" filename)
                state))
       ((mv same different theirs binary ours neither)
        (compare-regex-properties-entries entries within ver
                                          0 0 nil 0 nil 0))
       (- (cw "~x0 names are names here and there: ~x1 with the same code ~
               points, ~x2 with different ones.~%"
              (+ same different) same different))
       (- (cw "~x0 names there are not names here: ~x1.~%"
              (len theirs) (reverse theirs)))
       (others (compare-regex-properties-total ours))
       (- (cw "~x0 names here are not names there.  ~x1 are a binary ~
               property with a value.  The ~x2 others, for each property: ~
               ~x3.~%"
              (+ binary others) binary others ours))
       (- (cw "~x0 names are names neither here nor there.~%" neither)))
    state))

; Compare the entries of the crate.  For example:
;   (compare-regex-properties (version-v16.0.0) "/tmp/properties.lsp" state)

(defun compare-regex-properties (ver filename state)
  (declare (xargs :stobjs state))
  (compare-regex-properties-within (scalar-value-ranges) ver filename
                                   state))

; Compare the entries of Perl, on the scalar values that were assigned
; in the version of Unicode of its tables or before it.  For example:
;   (compare-perl-properties "15.0" (version-v16.0.0)
;                            "/tmp/perl-properties.lsp" state)

(defun compare-perl-properties (age-name ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv found age) (age-with-name age-name (age-versions)))
       ((unless (and found
                     (age<= age (version-age ver))))
        (prog2$ (cw "~x0 is not a version of Unicode up to that of the ~
                     tables.~%"
                    age-name)
                state)))
    (compare-regex-properties-within
     (ranges-intersection (age-at-most-ranges age ver)
                          (scalar-value-ranges))
     ver filename state)))
