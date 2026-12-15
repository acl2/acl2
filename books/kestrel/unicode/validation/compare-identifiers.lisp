; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../identifier-profiles")
(include-book "../immutable-identifiers")
(include-book "../whitespace-and-syntax")
(include-book "../hashtag-identifiers")
(include-book "../identifier-comparison")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines two functions that compare the identifiers of UAX #31
; of this library with those of other implementations, read from files:
; see the section "Validation" of ../README.md.
;
; The function compare-identifier-sets reads a file that the script
; icu-identifiers.py writes with the ICU library.  The file has one object,
; a list of entries of the form
;
;   (name (first . last) ...)
;
; where name is the name of a set of code points, as a string,
; and the pairs are the ranges of the set.  For each set, the function
; puts the ranges of the file and those of this library in normal form,
; in which a set has one list of ranges, and checks that they are equal.
;
; The function compare-identifier-strings reads a file that the script
; python-identifiers.py writes with Python.  The file has one object,
; a list of cases of the form
;
;   (code-points identifier name)
;
; where code-points is a string, identifier is t or nil according to
; whether the string is an identifier of Python, and name is the name
; that the parser of Python gives for the string, or nil if it gives none.
; For each case, the function checks that the string is an identifier
; for the classes of Python, which are the default classes of UAX #31
; with the underscore added to Start, exactly when identifier is t;
; and, if there is a name, that the name is
; the Normalization Form KC of the string.

(program)

; The ranges of this library for the name of a set.

(defun compare-identifiers-singletons (cps)
  (if (endp cps)
      nil
    (cons (range (car cps) (car cps))
          (compare-identifiers-singletons (cdr cps)))))

(defun compare-identifiers-white-space (cps class ver)
  (cond ((endp cps) nil)
        ((equal (pattern-white-space-class (car cps) ver) class)
         (cons (range (car cps) (car cps))
               (compare-identifiers-white-space (cdr cps) class ver)))
        (t (compare-identifiers-white-space (cdr cps) class ver))))

(defun compare-identifiers-ranges (name ver)
  (b* ((default (default-identifier-classes ver))
       (id (id-identifier-classes ver))
       (math (mathematical-compatibility-notation-profile default ver))
       (exclusion (default-ignorable-exclusion-profile default ver))
       (operator (operator-identifier-classes ver))
       (hashtag (hashtag-identifier-classes ver))
       (white-space (range-list-code-points (pattern-white-space-ranges ver))))
    (cond
     ((equal name "default Start") (identifier-classes->start default))
     ((equal name "default Continue") (identifier-classes->continue default))
     ((equal name "ID Start") (identifier-classes->start id))
     ((equal name "ID Continue") (identifier-classes->continue id))
     ((equal name "immutable") (immutable-identifier-ranges ver))
     ((equal name "ignorable format controls")
      (compare-identifiers-white-space
       white-space (white-space-class-ignorable-format-control) ver))
     ((equal name "horizontal space")
      (compare-identifiers-white-space
       white-space (white-space-class-horizontal-space) ver))
     ((equal name "operator Start") (identifier-classes->start operator))
     ((equal name "operator Continue") (identifier-classes->continue operator))
     ((equal name "hashtag Continue") (identifier-classes->continue hashtag))
     ((equal name "mathematical Start") (identifier-classes->start math))
     ((equal name "mathematical Continue")
      (identifier-classes->continue math))
     ((equal name "mathematical syntax")
      (mathematical-compatibility-notation-syntax-ranges ver))
     ((equal name "default ignorable exclusion Start")
      (identifier-classes->start exclusion))
     ((equal name "default ignorable exclusion Continue")
      (identifier-classes->continue exclusion))
     ((equal name "changed by full case folding, not Changes_When_Casefolded")
      (compare-identifiers-singletons (changes-when-casefolded-exceptions)))
     (t (er hard? 'compare-identifier-sets "Unknown set ~x0." name)))))

(defun compare-identifiers-pairs-to-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (car (car pairs)) (cdr (car pairs)))
          (compare-identifiers-pairs-to-ranges (cdr pairs)))))

(defun compare-identifier-sets-entries (entries ver ok)
  (if (endp entries)
      ok
    (b* ((name (car (car entries)))
         (theirs (ranges-normalize
                  (compare-identifiers-pairs-to-ranges (cdr (car entries)))))
         (ours (ranges-normalize (compare-identifiers-ranges name ver)))
         (same (equal theirs ours)))
      (prog2$
       (cw "~s0: ~x1 code points there, ~x2 here, ~
            ~x3 only there, ~x4 only here: ~s5~%"
           name
           (range-list-size theirs)
           (range-list-size ours)
           (range-list-size (ranges-difference theirs ours))
           (range-list-size (ranges-difference ours theirs))
           (if same "the same" "DIFFERENT"))
       (compare-identifier-sets-entries (cdr entries) ver (and ok same))))))

; Compare the sets of a file.  For example:
;   (compare-identifier-sets (version-v16.0.0) "/tmp/identifiers-16.lsp" state)

(defun compare-identifier-sets (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-identifier-sets
                    "Cannot read ~x0." filename)
                state))
       (ok (compare-identifier-sets-entries (car objects) ver t)))
    (prog2$ (cw (if ok
                    "All the sets are the same.~%"
                  "Some sets are DIFFERENT.~%"))
            state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The classes of the identifiers of Python.

(defun compare-identifiers-python-classes (ver)
  (identifier-classes-add (default-identifier-classes ver)
                          (list (range #x5F #x5F)) ; LOW LINE
                          nil
                          nil))

(defun compare-identifier-strings-cases (cases classes ver
                                               identifiers names different)
  (if (endp cases)
      (mv identifiers names different)
    (b* ((case (car cases))
         (cps (first case))
         (identifier (second case))
         (name (third case))
         (ours (identifier-syntax-p cps classes))
         (same (and (equal ours identifier)
                    (or (not name)
                        (equal (to-normalization-form
                                cps (normalization-form-nfkc) ver)
                               name)))))
      (prog2$
       (and (not same)
            (< different 10)
            (cw "DIFFERENT: ~x0: identifier ~x1 there, ~x2 here; ~
                 name ~x3 there, Normalization Form KC ~x4 here~%"
                cps identifier ours name
                (to-normalization-form cps (normalization-form-nfkc) ver)))
       (compare-identifier-strings-cases (cdr cases) classes ver
                                         (if identifier
                                             (+ 1 identifiers)
                                           identifiers)
                                         (if name (+ 1 names) names)
                                         (if same
                                             different
                                           (+ 1 different)))))))

; Compare the strings of a file.  For example:
;   (compare-identifier-strings (version-v16.0.0) "/tmp/strings-16.lsp" state)

(defun compare-identifier-strings (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (er hard? 'compare-identifier-strings
                    "Cannot read ~x0." filename)
                state))
       ((mv identifiers names different)
        (compare-identifier-strings-cases
         (car objects) (compare-identifiers-python-classes ver) ver 0 0 0)))
    (prog2$ (cw "~x0 strings, ~x1 identifiers there, ~x2 names there, ~
                 ~x3 different: ~s4~%"
                (len (car objects)) identifiers names different
                (if (equal different 0)
                    "the same"
                  "DIFFERENT"))
            state)))
