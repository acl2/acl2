; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The file emoji-test.txt of UTS #51, for each supported version of Unicode.
; Each of its lines has an emoji and its status: component, fully-qualified,
; minimally-qualified or unqualified.  The test checks:
;
;   - that the status of each line is the kind of emoji that the library gives
;     (emoji-qualification), but for the twelve emoji keycap sequences without
;     U+FE0F, which the file lists as unqualified and which are not emoji
;     sequences; and that the components are the code points with the
;     properties Emoji_Component and Emoji, but for the regional indicators
;     and the ASCII code points, as the header of the file says;
;
;   - that the emoji whose status is fully-qualified or component are the RGI
;     emoji (rgi-emoji-p), as the header says;
;
;   - that the emoji whose status is minimally-qualified or unqualified are
;     the RGI emoji with one or more of their U+FE0F removed, all of them, as
;     the header says.
;
; The book reads the file of each version from ../data/tests/emoji-test.tar.xz
; (see the book test-archives).

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../emoji-qualification")
(include-book "../range-operations")
(include-book "test-archives")

(acl2::controlled-configuration)

; (depends-on "../data/tests/emoji-test.tar.xz")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(program)

; The lines of the file that have data, as pairs of their code points and
; their status, after the pairs of ACC, which are in reverse order.  The first
; result is the first line that is not a line of the test; nil if there is
; none.

(defun emoji-test-parse (lines acc)
  (b* (((when (endp lines)) (mv nil (reverse acc)))
       (fields (test-file-fields (car lines)))
       ((unless (equal (len fields) 2)) (mv (car lines) nil))
       ((mv erp cps) (test-file-code-points (test-file-words (first fields))))
       (words (test-file-words (second fields)))
       ((unless (and (not erp)
                     (consp cps)
                     (equal (len words) 1)
                     (member-equal (first words)
                                   '("component" "fully-qualified"
                                     "minimally-qualified" "unqualified"))))
        (mv (car lines) nil)))
    (emoji-test-parse (cdr lines) (cons (cons cps (first words)) acc))))

; The kind of emoji that the library gives to a list of code points, as the
; file writes it; nil if it is not an emoji sequence.

(defun emoji-test-kind (cps ver)
  (cond ((fully-qualified-emoji-p cps ver) "fully-qualified")
        ((minimally-qualified-emoji-p cps ver) "minimally-qualified")
        ((unqualified-emoji-p cps ver) "unqualified")
        (t nil)))

; Whether a code point is a component as the header of the file says.

(defun emoji-test-component-p (cp ver)
  (and (emoji-component-p cp ver)
       (emoji-p cp ver)
       (not (regional-indicator-p cp ver))
       (<= #x80 cp)))

; The lines of a list whose status is not what the library gives, each as its
; code points, its status, and the kind that the library gives.

(defun emoji-test-differences (pairs ver)
  (b* (((when (endp pairs)) nil)
       ((cons cps status) (car pairs))
       (ok (if (equal status "component")
               (and (consp cps)
                    (endp (cdr cps))
                    (emoji-test-component-p (car cps) ver))
             (equal (emoji-test-kind cps ver) status)))
       (rest (emoji-test-differences (cdr pairs) ver)))
    (if ok
        rest
      (cons (list cps status (emoji-test-kind cps ver)) rest))))

; The code points of the lines of a list whose status is one of a list.

(defun emoji-test-with-status (pairs statuses)
  (cond ((endp pairs) nil)
        ((member-equal (cdr (car pairs)) statuses)
         (cons (car (car pairs))
               (emoji-test-with-status (cdr pairs) statuses)))
        (t (emoji-test-with-status (cdr pairs) statuses))))

; The number of the lines of a list with a status.

(defun emoji-test-count (pairs status)
  (cond ((endp pairs) 0)
        ((equal (cdr (car pairs)) status)
         (+ 1 (emoji-test-count (cdr pairs) status)))
        (t (emoji-test-count (cdr pairs) status))))

; Whether every list of a list is a member of another list.

(defun emoji-test-all-members-p (x y)
  (or (endp x)
      (and (member-equal (car x) y)
           (emoji-test-all-members-p (cdr x) y))))

; Whether every list of a list is an RGI emoji.

(defun emoji-test-all-rgi-p (cpss ver)
  (or (endp cpss)
      (and (rgi-emoji-p (car cpss) ver)
           (emoji-test-all-rgi-p (cdr cpss) ver))))

; The RGI emoji.

(defun emoji-test-singletons (cps)
  (if (endp cps)
      nil
    (cons (list (car cps)) (emoji-test-singletons (cdr cps)))))

(defun emoji-test-rgi (ver)
  (append (emoji-test-singletons
           (range-list-code-points (basic-emoji-character-ranges ver)))
          (basic-emoji-sequences ver)
          (emoji-keycap-sequences ver)
          (rgi-emoji-modifier-sequences ver)
          (rgi-emoji-flag-sequences ver)
          (rgi-emoji-tag-sequences ver)
          (rgi-emoji-zwj-sequences ver)))

; The components, as lists of one code point, among the code points of a list.

(defun emoji-test-components (cps ver)
  (cond ((endp cps) nil)
        ((emoji-test-component-p (car cps) ver)
         (cons (list (car cps)) (emoji-test-components (cdr cps) ver)))
        (t (emoji-test-components (cdr cps) ver))))

; The lists obtained from a list by removing some of its U+FE0F, none or more.

(defun emoji-test-cons-to-each (x lists)
  (if (endp lists)
      nil
    (cons (cons x (car lists)) (emoji-test-cons-to-each x (cdr lists)))))

(defun emoji-test-fe0f-variants (cps)
  (b* (((when (endp cps)) (list nil))
       (rest (emoji-test-fe0f-variants (cdr cps)))
       (with (emoji-test-cons-to-each (car cps) rest)))
    (if (equal (car cps) #xFE0F)
        (append with rest)
      with)))

; The lists obtained from each list of a list by removing one or more of its
; U+FE0F.

(defun emoji-test-fe0f-removals (cpss)
  (if (endp cpss)
      nil
    (append (remove-equal (car cpss) (emoji-test-fe0f-variants (car cpss)))
            (emoji-test-fe0f-removals (cdr cpss)))))

; The results of the test for the file of a version, given as its name and
; its text.  The first result is nil, or a message.

(defun emoji-test-file (name text ver)
  (b* (((mv bad-line pairs) (emoji-test-parse (test-file-data-lines text) nil))
       ((when bad-line)
        (mv (msg "~s0 has a line that is not a line of the test: ~x1."
                 name bad-line)
            nil))
       (full-or-component (emoji-test-with-status
                           pairs '("fully-qualified" "component")))
       (rgi (emoji-test-rgi ver))
       (lacking (emoji-test-with-status
                 pairs '("minimally-qualified" "unqualified")))
       (removals (emoji-test-fe0f-removals
                  (emoji-test-with-status pairs '("fully-qualified")))))
    (mv nil
        (list (len pairs)
              (list (emoji-test-count pairs "fully-qualified")
                    (emoji-test-count pairs "minimally-qualified")
                    (emoji-test-count pairs "unqualified")
                    (emoji-test-count pairs "component"))
              (emoji-test-differences pairs ver)
              (and (no-duplicatesp-equal (strip-cars pairs))
                   (emoji-test-all-rgi-p full-or-component ver)
                   (emoji-test-all-members-p rgi full-or-component))
              (emoji-test-all-members-p
               (emoji-test-components
                (range-list-code-points (emoji-component-ranges ver))
                ver)
               (emoji-test-with-status pairs '("component")))
              (and (emoji-test-all-members-p lacking removals)
                   (emoji-test-all-members-p removals lacking))))))

; For each version, given as its string and its value, read its file from the
; archive and test it.

(defun emoji-test-run (versions state)
  (declare (xargs :stobjs state))
  (b* (((when (endp versions)) (mv nil nil state))
       ((cons string ver) (car versions))
       (name (concatenate 'string string "/emoji-test.txt"))
       ((mv erp texts state)
        (test-archive-files "emoji-test.tar.xz" (list name) state))
       ((when erp) (mv erp nil state))
       ((mv erp result) (emoji-test-file name (car texts) ver))
       ((when erp) (mv erp nil state))
       ((mv erp rest state) (emoji-test-run (cdr versions) state)))
    (mv erp (cons (cons string result) rest) state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(logic) ; LOCAL events are skipped in program mode.

(local (comp t)) ; GCL needs compiled recursion for the full list.

(make-event
 (b* (((mv erp results state)
       (emoji-test-run (list (cons "16.0.0" (version-v16.0.0))
                             (cons "17.0.0" (version-v17.0.0))
                             (cons "18.0.0" (version-v18.0.0)))
                       state))
      ((when erp) (er soft 'emoji-test "~@0" erp)))
   (value `(defconst *emoji-test-results* ',results))))

; The twelve lines whose status is not what the library gives: the emoji keycap
; sequences without U+FE0F, which the file lists as unqualified, and which are
; not emoji sequences.

(defconst *emoji-test-keycaps-without-fe0f*
  '(((#x23 #x20E3) "unqualified" nil)
    ((#x2A #x20E3) "unqualified" nil)
    ((#x30 #x20E3) "unqualified" nil)
    ((#x31 #x20E3) "unqualified" nil)
    ((#x32 #x20E3) "unqualified" nil)
    ((#x33 #x20E3) "unqualified" nil)
    ((#x34 #x20E3) "unqualified" nil)
    ((#x35 #x20E3) "unqualified" nil)
    ((#x36 #x20E3) "unqualified" nil)
    ((#x37 #x20E3) "unqualified" nil)
    ((#x38 #x20E3) "unqualified" nil)
    ((#x39 #x20E3) "unqualified" nil)))

; For each version: the number of lines; the numbers of the fully-qualified,
; minimally-qualified, unqualified and component lines; the lines whose status
; is not what the library gives; and the results of the three other checks.

(assert-event
 (equal *emoji-test-results*
        `(("16.0.0" 5042 (3781 1009 243 9)
           ,*emoji-test-keycaps-without-fe0f* t t t)
          ("17.0.0" 5225 (3944 1029 243 9)
           ,*emoji-test-keycaps-without-fe0f* t t t)
          ("18.0.0" 5244 (3963 1029 243 9)
           ,*emoji-test-keycaps-without-fe0f* t t t))))
