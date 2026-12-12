; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
(in-package "UNICODE")

(include-book "../property-aliases")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines two functions for the comparison of the aliases
; of the values of the properties, and of their matching,
; with the crate icu_properties of ICU4X.
; The program names of the directory icu4x-oracle writes the names
; that the crate gives and what its parsers find:
; see that program for the cases that it writes,
; and the section "Validation" of ../README.md.
;
; The first function writes a file of names for that program to parse:
; for each property that the crate has names for,
; every alias of every value in this library, each as it is,
; as its key (see symbolic-value-key), and after `is';
; and the empty name and the name `is'.
;
; The second function compares the cases that the program writes:
; - the short and the long name of each value of the crate
;   are those of a value of the property in this library;
; - the value that the crate finds for a name exactly
;   is the one that this library finds (property-value-with-alias);
; - the value that the crate finds for a name loosely
;   is the one that this library finds without the rule
;   for an initial `is' (property-value-with-alias-key).
; It counts the cases that are the same and prints the others,
; up to ten of them.  The crate has names for values that are not
; in PropertyValueAliases.txt, which are codes of scripts:
; the function prints them, and counts their cases apart.
; It also counts the names for which the loose
; matching of UAX #44 (property-value-with-loose-alias),
; which has that rule, finds a value and the crate does not,
; and prints the values of this library that the crate has no names for.

(program)

(defconst *compare-property-names-properties*
  '("bc" "blk" "ea" "gc" "GCB" "hst" "InCB" "InSC" "jg" "jt" "lb" "nt"
    "sc" "SB" "vo" "WB"))

; The lines of the file of names, for the aliases of a value,
; for the values of a property, and for the properties.

(defun compare-property-names-of-aliases (property aliases)
  (if (endp aliases)
      nil
    (list* (concatenate 'string property " " (car aliases))
           (concatenate 'string property " "
                        (symbolic-value-key (car aliases)))
           (concatenate 'string property " is" (car aliases))
           (compare-property-names-of-aliases property (cdr aliases)))))

(defun compare-property-names-of-values (property lines)
  (if (endp lines)
      nil
    (append (compare-property-names-of-aliases property (car lines))
            (compare-property-names-of-values property (cdr lines)))))

(defun compare-property-names-of-properties (properties ver)
  (if (endp properties)
      nil
    (append (list (concatenate 'string (car properties) " ")
                  (concatenate 'string (car properties) " is"))
            (compare-property-names-of-values
             (car properties)
             (property-values (car properties) ver))
            (compare-property-names-of-properties (cdr properties) ver))))

(defun compare-property-names-write-lines (lines channel state)
  (declare (xargs :stobjs state))
  (if (endp lines)
      state
    (pprogn (princ$ (car lines) channel state)
            (newline channel state)
            (compare-property-names-write-lines (cdr lines) channel state))))

; Write the file of names.  For example:
;   (write-property-value-names (version-v16.0.0) "/tmp/names-16.txt" state)

(defun write-property-value-names (ver filename state)
  (declare (xargs :stobjs state))
  (b* ((lines (compare-property-names-of-properties
               *compare-property-names-properties* ver))
       ((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (prog2$ (cw "Cannot write ~s0.~%" filename) state))
       (state (compare-property-names-write-lines lines channel state))
       (state (close-output-channel channel state)))
    (prog2$ (cw "~x0 names written to ~s1.~%" (len lines) filename)
            state)))

; What this library gives for a case, in the form of the case.
; Eight lines of General_Category are for groups of values, such as L
; for the letters: the crate has them in another type than the values,
; with a parser of its own, for which the program writes the cases :group.

(defun compare-property-names-short (property line)
  (and line
       (not (and (equal property "gc")
                 (member-equal (car line)
                               '("C" "L" "LC" "M" "N" "P" "S" "Z"))))
       (property-value-short-name property line)))

(defun compare-property-names-ours (case ver)
  (case (car case)
    (:names
     (b* ((property (second case))
          (line (property-value-with-alias property (fourth case) ver)))
       (list :names property (third case)
             (compare-property-names-short property line)
             (and line (property-value-long-name property line)))))
    (:parse
     (b* ((property (second case))
          (name (third case)))
       (list :parse property name
             (compare-property-names-short
              property (property-value-with-alias property name ver))
             (compare-property-names-short
              property (property-value-with-alias-key property name ver)))))
    (:group
     (b* ((name (second case)))
       (list :group name
             (consp (property-value-with-alias "gc" name ver))
             (consp (property-value-with-alias-key "gc" name ver)))))
    (t nil)))

; The values that the crate has names for and that are not in this
; library, each as its property and its short name there.

(defun compare-property-names-extra (cases ver)
  (cond ((endp cases) nil)
        ((and (eq (car (car cases)) :names)
              (not (property-value-with-alias (second (car cases))
                                              (fourth (car cases))
                                              ver)))
         (cons (list (second (car cases)) (fourth (car cases)))
               (compare-property-names-extra (cdr cases) ver)))
        (t (compare-property-names-extra (cdr cases) ver))))

; Whether a case is about one of those values.

(defun compare-property-names-extra-case-p (case extra)
  (case (car case)
    (:names (member-equal (list (second case) (fourth case)) extra))
    (:parse (or (member-equal (list (second case) (fourth case)) extra)
                (member-equal (list (second case) (fifth case)) extra)))
    (t nil)))

; The cases: the counts, and the short names that the crate has,
; each after its property.

(defun compare-property-names-cases (cases ver extra same different
                                           extra-cases with-is seen)
  (b* (((when (endp cases))
        (mv same different extra-cases with-is seen))
       (case (car cases))
       ((when (compare-property-names-extra-case-p case extra))
        (compare-property-names-cases (cdr cases) ver extra same different
                                      (+ 1 extra-cases) with-is seen))
       (seen (if (eq (car case) :names)
                 (cons (list (second case) (fourth case)) seen)
               seen))
       (with-is (if (and (eq (car case) :parse)
                         (not (fifth case))
                         (compare-property-names-short
                          (second case)
                          (property-value-with-loose-alias
                           (second case) (third case) ver)))
                    (+ 1 with-is)
                  with-is))
       (ours (compare-property-names-ours case ver))
       ((when (equal ours case))
        (compare-property-names-cases (cdr cases) ver extra (+ 1 same)
                                      different extra-cases with-is seen)))
    (prog2$
     (and (< different 10)
          (cw "Different: there ~x0~%           here  ~x1~%" case ours))
     (compare-property-names-cases (cdr cases) ver extra same
                                   (+ 1 different) extra-cases with-is
                                   seen))))

; The values of this library, of the properties that the crate has names
; for in the file, that the crate has no names for.

(defun compare-property-names-missing-values (property lines seen)
  (cond ((endp lines) nil)
        ((or (not (compare-property-names-short property (car lines)))
             (member-equal (list property
                                 (property-value-short-name property
                                                            (car lines)))
                           seen))
         (compare-property-names-missing-values property (cdr lines) seen))
        (t (cons (list property
                       (property-value-short-name property (car lines)))
                 (compare-property-names-missing-values
                  property (cdr lines) seen)))))

(defun compare-property-names-missing (properties ver seen)
  (cond ((endp properties) nil)
        ((not (assoc-equal (car properties) seen))
         (compare-property-names-missing (cdr properties) ver seen))
        (t (append (compare-property-names-missing-values
                    (car properties)
                    (property-values (car properties) ver)
                    seen)
                   (compare-property-names-missing (cdr properties)
                                                   ver seen)))))

; Compare the cases of a file.  For example:
;   (compare-property-names (version-v16.0.0) "/tmp/names-16.lsp" state)

(defun compare-property-names (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (cw "Cannot read the cases from ~s0.~%" filename)
                state))
       (cases (car objects))
       (extra (compare-property-names-extra cases ver))
       ((mv same different extra-cases with-is seen)
        (compare-property-names-cases cases ver extra 0 0 0 0 nil))
       (- (cw "~x0 cases: ~x1 the same, ~x2 different.~%"
              (+ same different) same different))
       (- (cw "~x0 values with names there are values here.~%" (len seen)))
       (- (cw "~x0 values with names there are not in ~
               PropertyValueAliases.txt, with ~x1 cases: ~x2.~%"
              (len extra) extra-cases extra))
       (- (cw "~x0 names find a value here by the rule for an initial ~
               `is' and none there.~%"
              with-is))
       (- (cw "Values here without names there: ~x0.~%"
              (compare-property-names-missing
               *compare-property-names-properties* ver seen))))
    state))
