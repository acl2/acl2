; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../compatibility-properties")
(include-book "../simple-loose-matches")
(include-book "../line-boundaries")
(include-book "../numeric")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the parts of UTS #18
; (Unicode Regular Expressions) of this library
; with those of other implementations, read from a file:
; see the section "Validation" of ../README.md.
;
; The function compare-regular-expressions reads a file that the script
; icu-regular-expressions.py writes with the ICU library,
; or that the script python-regular-expressions.py writes with Python.
; The file has one object, a list of three lists.
;
; The first list has entries of the form
;
;   (name (first . last) ...)
;
; where name is the name of a set of code points, as a string,
; and the pairs are the ranges of the set.  For each set, the function
; puts the ranges of the file and those of this library in normal form,
; in which a set has one list of ranges, and checks that they are equal.
;
; The second list has entries of the form
;
;   (code-point member ...)
;
; one for each code point that matches another one without regard to case,
; with the code points that match it, itself among them.
; The function checks that the code points of the entries,
; which are in increasing order,
; are those of simple-case-variants, in the same order,
; and that the members are those of simple-case-equivalents.
;
; The third list has entries of the form
;
;   (text line ...)
;
; where text is a list of code points and the lines are
; the pieces of the text between its newline sequences.
; The function checks that the lines are those of logical-lines.

(program)

; The ranges of this library for the name of a set.

; The code points that are a newline sequence by themselves have White_Space
; (theorem white-space-p-when-newline-character-p),
; so they are found among the code points of that property.

(defun compare-regular-expressions-newline-ranges (cps)
  (cond ((endp cps) nil)
        ((newline-character-p (car cps))
         (cons (range (car cps) (car cps))
               (compare-regular-expressions-newline-ranges (cdr cps))))
        (t (compare-regular-expressions-newline-ranges (cdr cps)))))

(defun compare-regular-expressions-ranges (name ver)
  (b* ((standard (compatibility-variant-standard))
       (posix (compatibility-variant-posix))
       (newlines (compare-regular-expressions-newline-ranges
                  (range-list-code-points (white-space-ranges ver)))))
    (cond
     ;; The table of [UTS #18, Annex C].
     ((equal name "alpha")
      (compatibility-property-ranges
       (compatibility-property-alpha) standard ver))
     ((equal name "lower")
      (compatibility-property-ranges
       (compatibility-property-lower) standard ver))
     ((equal name "upper")
      (compatibility-property-ranges
       (compatibility-property-upper) standard ver))
     ((equal name "punct")
      (compatibility-property-ranges
       (compatibility-property-punct) standard ver))
     ((equal name "digit")
      (compatibility-property-ranges
       (compatibility-property-digit) standard ver))
     ((equal name "xdigit")
      (compatibility-property-ranges
       (compatibility-property-xdigit) standard ver))
     ((equal name "alnum")
      (compatibility-property-ranges
       (compatibility-property-alnum) standard ver))
     ((equal name "space")
      (compatibility-property-ranges
       (compatibility-property-space) standard ver))
     ((equal name "blank")
      (compatibility-property-ranges
       (compatibility-property-blank) standard ver))
     ((equal name "cntrl")
      (compatibility-property-ranges
       (compatibility-property-cntrl) standard ver))
     ((equal name "graph")
      (compatibility-property-ranges
       (compatibility-property-graph) standard ver))
     ((equal name "print")
      (compatibility-property-ranges
       (compatibility-property-print) standard ver))
     ((equal name "word")
      (compatibility-property-ranges
       (compatibility-property-word) standard ver))
     ((equal name "POSIX punct")
      (compatibility-property-ranges
       (compatibility-property-punct) posix ver))
     ((equal name "POSIX digit")
      (compatibility-property-ranges
       (compatibility-property-digit) posix ver))
     ((equal name "POSIX xdigit")
      (compatibility-property-ranges
       (compatibility-property-xdigit) posix ver))
     ((equal name "POSIX alnum")
      (compatibility-property-ranges
       (compatibility-property-alnum) posix ver))
     ;; The properties that ICU implements by functions of its own.
     ((equal name "ICU [:alnum:]")
      (compatibility-property-ranges
       (compatibility-property-alnum) standard ver))
     ((equal name "ICU [:blank:]")
      (compatibility-property-ranges
       (compatibility-property-blank) standard ver))
     ((equal name "ICU [:graph:]")
      (compatibility-property-ranges
       (compatibility-property-graph) standard ver))
     ((equal name "ICU [:print:]")
      (compatibility-property-ranges
       (compatibility-property-print) standard ver))
     ((equal name "ICU [:xdigit:]")
      (compatibility-property-ranges
       (compatibility-property-xdigit) standard ver))
     ;; The classes of the regular expressions of ICU.
     ((equal name "regular expression word character")
      (compatibility-property-ranges
       (compatibility-property-word) standard ver))
     ((equal name "regular expression digit")
      (compatibility-property-ranges
       (compatibility-property-digit) standard ver))
     ((equal name "regular expression white space")
      (compatibility-property-ranges
       (compatibility-property-space) standard ver))
     ((equal name "regular expression horizontal white space")
      (compatibility-property-ranges
       (compatibility-property-blank) standard ver))
     ((equal name "regular expression vertical white space")
      newlines)
     ((equal name "regular expression newline sequence of one code point")
      newlines)
     ;; Closures under simple case folding.
     ((equal name "closure of lower")
      (ranges-simple-case-closure (lowercase-ranges ver) ver))
     ((equal name "closure of upper")
      (ranges-simple-case-closure (uppercase-ranges ver) ver))
     ((equal name "closure of alpha")
      (ranges-simple-case-closure (alphabetic-ranges ver) ver))
     ((equal name "closure of ASCII")
      (ranges-simple-case-closure (list (range #x0000 #x007F)) ver))
     ((equal name "closure of the marks")
      (ranges-simple-case-closure (general-category-mark-ranges ver) ver))
     ((equal name "closure of the example of UTS #18")
      (ranges-simple-case-closure
       (ranges-union (block-ranges "Phonetic Extensions" ver)
                     (list (range #x0041 #x0045)))
       ver))
     ;; The classes of the regular expressions of Python.
     ;; The digits are the decimal digits.
     ((equal name "Python digit")
      (compatibility-property-ranges
       (compatibility-property-digit) standard ver))
     ;; The white space characters are those that have White_Space
     ;; and the four information separators from U+001C to U+001F.
     ((equal name "Python white space")
      (ranges-union (white-space-ranges ver)
                    (list (range #x001C #x001F))))
     ;; The word characters are the letters,
     ;; the code points whose Numeric_Type is not None, and U+005F LOW LINE.
     ((equal name "Python word character")
      (ranges-union
       (ranges-union
        (ranges-union
         (general-category-ranges (general-category-uppercase-letter) ver)
         (general-category-ranges (general-category-lowercase-letter) ver))
        (ranges-union
         (general-category-ranges (general-category-titlecase-letter) ver)
         (ranges-union
          (general-category-ranges (general-category-modifier-letter) ver)
          (general-category-ranges (general-category-other-letter) ver))))
       (ranges-union
        (ranges-union
         (numeric-type-ranges (numeric-type-decimal) ver)
         (numeric-type-ranges (numeric-type-digit) ver))
        (ranges-union
         (numeric-type-ranges (numeric-type-numeric) ver)
         (list (range #x005F #x005F))))))
     (t (er hard? 'compare-regular-expressions "Unknown set ~x0." name)))))

(defun compare-regular-expressions-pairs-to-ranges (pairs)
  (if (endp pairs)
      nil
    (cons (range (car (car pairs)) (cdr (car pairs)))
          (compare-regular-expressions-pairs-to-ranges (cdr pairs)))))

(defun compare-regular-expressions-sets (entries ver ok)
  (if (endp entries)
      ok
    (b* ((name (car (car entries)))
         (theirs (ranges-normalize
                  (compare-regular-expressions-pairs-to-ranges
                   (cdr (car entries)))))
         (ours (ranges-normalize
                (compare-regular-expressions-ranges name ver)))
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
       (compare-regular-expressions-sets (cdr entries) ver (and ok same))))))

; The code points that match a code point without regard to case.

(defun compare-regular-expressions-classes (entries variants ver different)
  (cond
   ((and (endp entries) (endp variants)) different)
   ((or (endp entries) (endp variants))
    (prog2$ (cw "DIFFERENT: ~x0 more code points there, ~x1 more here~%"
                (len entries) (len variants))
            (+ 1 different)))
   (t (b* ((cp (car (car entries)))
           (members (cdr (car entries)))
           (ours (simple-case-equivalents cp ver))
           (same (and (equal cp (car variants))
                      (equal (len members) (len ours))
                      (subsetp-equal members ours)
                      (subsetp-equal ours members))))
        (prog2$
         (and (not same)
              (< different 10)
              (cw "DIFFERENT: ~x0 with ~x1 there, ~x2 with ~x3 here~%"
                  cp members (car variants)
                  (simple-case-equivalents (car variants) ver)))
         (compare-regular-expressions-classes (cdr entries)
                                              (cdr variants)
                                              ver
                                              (if same
                                                  different
                                                (+ 1 different))))))))

; The lines of texts.

(defun compare-regular-expressions-lines (entries different)
  (if (endp entries)
      different
    (b* ((text (car (car entries)))
         (lines (cdr (car entries)))
         (ours (logical-lines text))
         (same (equal lines ours)))
      (prog2$
       (and (not same)
            (< different 10)
            (cw "DIFFERENT: ~x0: lines ~x1 there, ~x2 here~%"
                text lines ours))
       (compare-regular-expressions-lines (cdr entries)
                                          (if same
                                              different
                                            (+ 1 different)))))))

; Compare with a file.  For example:
;   (compare-regular-expressions (version-v16.0.0) "/tmp/regex-16.lsp" state)

(defun compare-regular-expressions (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))
                     (equal (len (car objects)) 3)
                     (true-listp (first (car objects)))
                     (true-listp (second (car objects)))
                     (true-listp (third (car objects)))))
        (prog2$ (er hard? 'compare-regular-expressions
                    "Cannot read ~x0." filename)
                state))
       (sets (first (car objects)))
       (classes (second (car objects)))
       (lines (third (car objects)))
       (sets-ok (compare-regular-expressions-sets sets ver t))
       (- (cw (if sets-ok
                  "All the sets are the same.~%"
                "Some sets are DIFFERENT.~%")))
       ((when (and (endp classes) (endp lines))) state)
       (classes-different
        (compare-regular-expressions-classes
         classes (simple-case-variants ver) ver 0))
       (- (cw "~x0 code points that match another one there, ~x1 here, ~
               ~x2 different: ~s3~%"
              (len classes)
              (len (simple-case-variants ver))
              classes-different
              (if (equal classes-different 0) "the same" "DIFFERENT")))
       (lines-different (compare-regular-expressions-lines lines 0)))
    (prog2$ (cw "~x0 texts, ~x1 different: ~s2~%"
                (len lines)
                lines-different
                (if (equal lines-different 0) "the same" "DIFFERENT"))
            state)))
