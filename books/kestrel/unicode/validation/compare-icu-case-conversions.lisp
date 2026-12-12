; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
(in-package "UNICODE")

(include-book "../icu-case-conversions")
(include-book "../turkic-case-folding")
(include-book "std/io/read-file-objects" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a function that compares the case conversions
; of the book icu-case-conversions, and the case mappings and foldings
; that they build on, with those of the crate icu_casemap of ICU4X,
; on cases that are read from a file.
; The program in the directory icu4x-case-conversions writes such a file,
; and describes the cases:
; see also the section "Validation" of ../README.md.
;
; The file has one object, a list of cases.
; The cases :simple, :single and :closure are for one code point each,
; and the file has them only for the code points where they say something;
; the function checks every code point except the surrogates,
; and takes a code point without a case to map to itself
; and to have an empty closure.
; The function counts the cases where this library gives the same,
; and prints the others, up to ten of each kind,
; and how many they are for each operation and language.
;
; The documentation of the crate says that the case closure
; of a code point does not have the code point,
; and that the case closure of a string does not have the string.
; The crate adds them in some cases; this library does not.
; The function counts these cases apart, and compares the rest of them.

(program)

(defun compare-icu-language (name)
  (case name
    (:root (icu-case-language-root))
    (:lt (icu-case-language-special-casing (casing-language-lithuanian)))
    (:tr (icu-case-language-special-casing (casing-language-turkish)))
    (:az (icu-case-language-special-casing (casing-language-azerbaijani)))
    (:el (icu-case-language-greek))
    (:nl (icu-case-language-dutch))
    (:hy (icu-case-language-armenian))
    (t (er hard? 'compare-icu-language "Unknown language ~x0." name))))

(defun compare-icu-adjustment (name)
  (case name
    (:none (icu-leading-adjustment-none))
    (:auto (icu-leading-adjustment-auto))
    (:to-cased (icu-leading-adjustment-to-cased))
    (t (er hard? 'compare-icu-adjustment "Unknown adjustment ~x0." name))))

(defun compare-icu-same-set (x y)
  (and (no-duplicatesp-equal x)
       (equal (len x) (len y))
       (subsetp-equal x y)))

; What this library gives for a case of a string, in the form of the case.

(defun compare-icu-case-ours (case ver)
  (case (car case)
    (:upper
     (list :upper (second case) (third case)
           (icu-to-uppercase (third case)
                             (compare-icu-language (second case))
                             ver)))
    (:lower
     (list :lower (second case) (third case)
           (icu-to-lowercase (third case)
                             (compare-icu-language (second case))
                             ver)))
    (:title
     (list :title (second case) (third case) (fourth case) (fifth case)
           (icu-titlecase-segment (fifth case)
                                  (compare-icu-language (second case))
                                  (compare-icu-adjustment (third case))
                                  (eq (fourth case) :lower)
                                  ver)))
    (:fold
     (list :fold (second case) (to-casefold (second case) ver)))
    (:fold-turkic
     (list :fold-turkic (second case)
           (to-turkic-casefold (second case) ver)))
    (:string-closure
     (b* ((string (second case))
          (cps (icu-string-case-closure string ver)))
       (list :string-closure
             string
             (consp cps)
             ;; the code points are compared as sets
             (if (compare-icu-same-set cps (fourth case))
                 (fourth case)
               cps)
             nil)))
    (t nil)))

; The operation and the language of a case, for the count of the differences.

(defun compare-icu-case-key (case)
  (if (member-eq (car case) '(:upper :lower :title))
      (list (first case) (second case))
    (list (first case))))

(defun compare-icu-count (key counts)
  (b* ((entry (assoc-equal key counts)))
    (put-assoc-equal key (+ 1 (if entry (cdr entry) 0)) counts)))

; The cases of strings, and the tables of the cases of code points.
; with-string counts the closures of strings that have the string.

(defun compare-icu-string-cases (cases ver same different with-string counts
                                       simple single closure)
  (b* (((when (endp cases))
        (mv same different with-string counts simple single closure))
       (case (car cases)))
    (case (car case)
      (:simple (compare-icu-string-cases
                (cdr cases) ver same different with-string counts
                (hons-acons (second case) (cddr case) simple)
                single closure))
      (:single (compare-icu-string-cases
                (cdr cases) ver same different with-string counts simple
                (hons-acons (hons (second case) (third case))
                            (cdddr case)
                            single)
                closure))
      (:closure (compare-icu-string-cases
                 (cdr cases) ver same different with-string counts
                 simple single
                 (hons-acons (second case) (cddr case) closure)))
      (t (b* ((has-string (and (eq (car case) :string-closure)
                               (member-equal (second case) (fifth case))))
              (with-string (if has-string (+ 1 with-string) with-string))
              (theirs (if has-string
                          (list :string-closure
                                (second case)
                                (third case)
                                (fourth case)
                                (remove-equal (second case) (fifth case)))
                        case))
              (ours (compare-icu-case-ours case ver))
              ((when (equal ours theirs))
               (compare-icu-string-cases
                (cdr cases) ver (+ 1 same) different with-string counts
                simple single closure)))
           (prog2$
            (and (< different 10)
                 (cw "Different: there ~x0~%           here  ~x1~%"
                     case ours))
            (compare-icu-string-cases
             (cdr cases) ver same (+ 1 different) with-string
             (compare-icu-count (compare-icu-case-key case) counts)
             simple single closure)))))))

(defconst *compare-icu-languages*
  '(:root :lt :tr :az :el :nl :hy))

; The simple mappings of every code point from cp up.

(defun compare-icu-simple (cp ver simple same different)
  (b* (((when (> cp #x10FFFF)) (mv same different))
       ((when (and (<= #xD800 cp) (<= cp #xDFFF)))
        (compare-icu-simple (+ 1 cp) ver simple same different))
       (theirs (b* ((entry (hons-get cp simple)))
                 (if entry (cdr entry) (list cp cp cp cp cp))))
       (ours (list (simple-lowercase-mapping cp ver)
                   (simple-uppercase-mapping cp ver)
                   (simple-titlecase-mapping cp ver)
                   (simple-case-folding cp ver)
                   (turkic-simple-case-folding cp ver)))
       ((when (equal ours theirs))
        (compare-icu-simple (+ 1 cp) ver simple (+ 1 same) different)))
    (prog2$
     (and (< different 10)
          (cw "Different simple mappings of ~x0: there ~x1, here ~x2~%"
              cp theirs ours))
     (compare-icu-simple (+ 1 cp) ver simple same (+ 1 different)))))

; The conversions of the string of each code point from cp up,
; for each language of a list.

(defun compare-icu-single-languages (cp languages ver single same different)
  (b* (((when (endp languages)) (mv same different))
       (name (car languages))
       (language (compare-icu-language name))
       (theirs (b* ((entry (hons-get (hons name cp) single)))
                 (if entry
                     (cdr entry)
                   (list (list cp) (list cp) (list cp)))))
       (ours (list (icu-to-uppercase (list cp) language ver)
                   (icu-to-lowercase (list cp) language ver)
                   (icu-titlecase-segment (list cp)
                                          language
                                          (icu-leading-adjustment-auto)
                                          t
                                          ver)))
       ((when (equal ours theirs))
        (compare-icu-single-languages cp (cdr languages) ver single
                                      (+ 1 same) different)))
    (prog2$
     (and (< different 10)
          (cw "Different conversions of ~x0 for ~x1: there ~x2, here ~x3~%"
              cp name theirs ours))
     (compare-icu-single-languages cp (cdr languages) ver single
                                   same (+ 1 different)))))

(defun compare-icu-single (cp ver single same different)
  (b* (((when (> cp #x10FFFF)) (mv same different))
       ((when (and (<= #xD800 cp) (<= cp #xDFFF)))
        (compare-icu-single (+ 1 cp) ver single same different))
       ((mv same different)
        (compare-icu-single-languages cp *compare-icu-languages* ver single
                                      same different)))
    (compare-icu-single (+ 1 cp) ver single same different)))

; The case closure of every code point from cp up.
; with-itself counts the closures that have the code point.

(defun compare-icu-closure (cp ver closure same different with-itself)
  (b* (((when (> cp #x10FFFF)) (mv same different with-itself))
       ((when (and (<= #xD800 cp) (<= cp #xDFFF)))
        (compare-icu-closure (+ 1 cp) ver closure same different
                             with-itself))
       (theirs (b* ((entry (hons-get cp closure)))
                 (if entry (cdr entry) (list nil nil))))
       (has-itself (member cp (first theirs)))
       (with-itself (if has-itself (+ 1 with-itself) with-itself))
       (theirs (list (remove cp (first theirs)) (second theirs)))
       (cps (icu-case-closure-code-points cp ver))
       (string (icu-case-closure-string cp ver))
       (ours (list (if (compare-icu-same-set cps (first theirs))
                       (first theirs)
                     cps)
                   (and string (list string))))
       ((when (equal ours theirs))
        (compare-icu-closure (+ 1 cp) ver closure (+ 1 same) different
                             with-itself)))
    (prog2$
     (and (< different 10)
          (cw "Different closure of ~x0: there ~x1, here ~x2~%"
              cp theirs ours))
     (compare-icu-closure (+ 1 cp) ver closure same (+ 1 different)
                          with-itself))))

; Compare the cases of a file.  For example:
;   (compare-icu-case-conversions (version-v16.0.0) "/tmp/cc-16.lsp" state)

(defun compare-icu-case-conversions (ver filename state)
  (declare (xargs :stobjs state))
  (b* (((mv objects state) (acl2::read-file-objects filename state))
       ((unless (and (consp objects)
                     (true-listp (car objects))))
        (prog2$ (cw "Cannot read the cases from ~s0.~%" filename)
                state))
       (cases (car objects))
       ((mv same different with-string counts simple single closure)
        (compare-icu-string-cases cases ver 0 0 0 nil nil nil nil))
       (- (cw "~x0 cases of strings: ~x1 the same, ~x2 different.~%"
              (+ same different) same different))
       (- (and counts
               (cw "The different cases, by operation and language: ~x0.~%"
                   counts)))
       (- (cw "~x0 closures of strings there have the string itself.~%"
              with-string))
       ((mv same different) (compare-icu-simple 0 ver simple 0 0))
       (- (cw "Simple mappings of ~x0 code points (~x1 in the file): ~
               ~x2 the same, ~x3 different.~%"
              (+ same different) (len simple) same different))
       ((mv same different) (compare-icu-single 0 ver single 0 0))
       (- (cw "Conversions of ~x0 code points in a language ~
               (~x1 in the file): ~x2 the same, ~x3 different.~%"
              (+ same different) (len single) same different))
       ((mv same different with-itself)
        (compare-icu-closure 0 ver closure 0 0 0))
       (- (cw "Closures of ~x0 code points (~x1 in the file): ~
               ~x2 the same, ~x3 different.~%"
              (+ same different) (len closure) same different))
       (- (cw "~x0 closures of code points there have the code point ~
               itself.~%"
              with-itself))
       (- (fast-alist-free simple))
       (- (fast-alist-free single))
       (- (fast-alist-free closure)))
    state))
