; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "source-code-plain-text")

(local (include-book "std/lists/top" :dir :system))
(local (include-book "arithmetic/top" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The bidirectional classes of the characters that the conversion inserts,
; in every version: U+200E LEFT-TO-RIGHT MARK, U+2068 FIRST STRONG ISOLATE,
; U+2069 POP DIRECTIONAL ISOLATE and U+202C POP DIRECTIONAL FORMATTING.

(defrulel classes-of-inserted-characters-at-version-fix
  (b* ((ver (version-fix ver)))
    (and (equal (bidi-class-kind (code-point-bidi-class #x200E ver))
                :left-to-right)
         (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
                :first-strong-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
                :pop-directional-isolate)
         (equal (bidi-class-kind (code-point-bidi-class #x202C ver))
                :pop-directional-format)))
  :rule-classes nil
  :enable version-fix-in-terms-of-version-case)

(defrulel classes-of-inserted-characters
  (and (equal (bidi-class-kind (code-point-bidi-class #x200E ver))
              :left-to-right)
       (equal (bidi-class-kind (code-point-bidi-class #x2068 ver))
              :first-strong-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x2069 ver))
              :pop-directional-isolate)
       (equal (bidi-class-kind (code-point-bidi-class #x202C ver))
              :pop-directional-format))
  :use classes-of-inserted-characters-at-version-fix)

;;;;;;;;;;;;;;;;;;;;

; The marks that are taken out of a whitespace atom.

(defrulel remove-implicit-marks-of-remove-implicit-marks
  (equal (remove-implicit-marks (remove-implicit-marks cps))
         (remove-implicit-marks cps))
  :induct (remove-implicit-marks cps)
  :enable remove-implicit-marks)

(defrulel remove-implicit-marks-of-cons-of-mark
  (equal (remove-implicit-marks (cons #x200E cps))
         (remove-implicit-marks cps))
  :enable remove-implicit-marks)

;;;;;;;;;;;;;;;;;;;;

; Lists of code points without a paragraph separator.

(defrulel has-paragraph-separator-p-when-not-consp
  (implies (not (consp cps))
           (not (has-paragraph-separator-p cps ver)))
  :enable has-paragraph-separator-p)

(defrulel has-paragraph-separator-p-of-append
  (equal (has-paragraph-separator-p (append cps1 cps2) ver)
         (or (has-paragraph-separator-p cps1 ver)
             (has-paragraph-separator-p cps2 ver)))
  :induct (len cps1)
  :enable (has-paragraph-separator-p len))

(defrulel has-paragraph-separator-p-of-repeat-of-pdi
  (not (has-paragraph-separator-p (repeat count #x2069) ver))
  :induct (repeat count #x2069)
  :enable (has-paragraph-separator-p repeat))

(defrulel has-paragraph-separator-p-of-repeat-of-pdf
  (not (has-paragraph-separator-p (repeat count #x202C) ver))
  :induct (repeat count #x202C)
  :enable (has-paragraph-separator-p repeat))

(defrulel has-paragraph-separator-p-of-cons-of-fsi
  (equal (has-paragraph-separator-p (cons #x2068 cps) ver)
         (has-paragraph-separator-p cps ver))
  :enable has-paragraph-separator-p)

(defrulel after-last-paragraph-separator-when-no-separator
  (implies (not (has-paragraph-separator-p cps ver))
           (equal (after-last-paragraph-separator cps ver)
                  (code-point-list-fix cps)))
  :enable after-last-paragraph-separator)

;;;;;;;;;;;;;;;;;;;;

; The test of the start of a comment content atom.

(defrulel atom-starts-right-to-left-p-when-not-consp
  (implies (not (consp cps))
           (not (atom-starts-right-to-left-p cps numbers ver)))
  :enable atom-starts-right-to-left-p)

(defrulel atom-starts-right-to-left-p-of-append
  (implies (and (not (atom-starts-right-to-left-p cps1 nil ver))
                (not (atom-starts-right-to-left-p cps2 nil ver)))
           (not (atom-starts-right-to-left-p (append cps1 cps2) nil ver)))
  :induct (len cps1)
  :enable (atom-starts-right-to-left-p len))

(defrulel atom-starts-right-to-left-p-of-repeat-of-pdi
  (not (atom-starts-right-to-left-p (repeat count #x2069) nil ver))
  :induct (repeat count #x2069)
  :enable (atom-starts-right-to-left-p repeat))

(defrulel atom-starts-right-to-left-p-of-repeat-of-pdf
  (not (atom-starts-right-to-left-p (repeat count #x202C) nil ver))
  :induct (repeat count #x202C)
  :enable (atom-starts-right-to-left-p repeat))

;;;;;;;;;;;;;;;;;;;;

; The isolate initiators without a matching PDI.

(defrulel unmatched-isolate-initiators-when-not-consp
  (implies (not (consp cps))
           (equal (unmatched-isolate-initiators cps open ver)
                  (nfix open)))
  :enable unmatched-isolate-initiators)

(defrulel unmatched-isolate-initiators-of-append
  (implies (not (has-paragraph-separator-p cps1 ver))
           (equal (unmatched-isolate-initiators (append cps1 cps2) open ver)
                  (unmatched-isolate-initiators
                   cps2
                   (unmatched-isolate-initiators cps1 open ver)
                   ver)))
  :induct (unmatched-isolate-initiators cps1 open ver)
  :enable (unmatched-isolate-initiators has-paragraph-separator-p))

(defrulel unmatched-isolate-initiators-of-repeat-of-pdi
  (implies (and (natp open)
                (natp count))
           (equal (unmatched-isolate-initiators (repeat count #x2069)
                                                open ver)
                  (nfix (- open count))))
  :induct (repeat-open-induction count open)
  :enable (unmatched-isolate-initiators
           repeat
           bidi-class-isolate-initiator-p
           natp
           nfix
           fix)
  :prep-lemmas
  ((defun repeat-open-induction (count open)
     (if (zp count)
         open
       (repeat-open-induction (- count 1)
                              (if (> (nfix open) 0) (- (nfix open) 1) 0))))))

(defrulel unmatched-isolate-initiators-of-repeat-of-pdf
  (equal (unmatched-isolate-initiators (repeat count #x202C) open ver)
         (nfix open))
  :induct (repeat count #x202C)
  :enable (unmatched-isolate-initiators
           repeat
           bidi-class-isolate-initiator-p))

;;;;;;;;;;;;;;;;;;;;

; The embedding initiators, in no isolate, without a matching PDF.

(defrulel unmatched-embedding-initiators-when-not-consp
  (implies (not (consp cps))
           (equal (unmatched-embedding-initiators cps isolates embeddings
                                                  ver)
                  (nfix embeddings)))
  :enable unmatched-embedding-initiators)

(defrulel nfix-when-natp
  (implies (natp x)
           (equal (nfix x) x))
  :enable nfix)

(defrulel unmatched-embedding-initiators-of-append
  (implies (and (not (has-paragraph-separator-p cps1 ver))
                (natp isolates)
                (natp embeddings))
           (equal (unmatched-embedding-initiators (append cps1 cps2)
                                                  isolates embeddings ver)
                  (unmatched-embedding-initiators
                   cps2
                   (unmatched-isolate-initiators cps1 isolates ver)
                   (unmatched-embedding-initiators cps1 isolates embeddings
                                                   ver)
                   ver)))
  :induct (unmatched-embedding-initiators cps1 isolates embeddings ver)
  :enable (unmatched-embedding-initiators
           unmatched-isolate-initiators
           has-paragraph-separator-p
           bidi-class-isolate-initiator-p
           natp))

(defrulel unmatched-embedding-initiators-of-repeat-of-pdi
  (implies (and (natp isolates)
                (natp embeddings))
           (equal (unmatched-embedding-initiators (repeat count #x2069)
                                                  isolates embeddings ver)
                  embeddings))
  :induct (repeat-open-induction count isolates)
  :enable (unmatched-embedding-initiators repeat natp nfix fix)
  :prep-lemmas
  ((defun repeat-open-induction (count open)
     (if (zp count)
         open
       (repeat-open-induction (- count 1)
                              (if (> (nfix open) 0) (- (nfix open) 1) 0))))))

(defrulel unmatched-embedding-initiators-of-repeat-of-pdf
  (implies (and (natp embeddings)
                (natp count))
           (equal (unmatched-embedding-initiators (repeat count #x202C)
                                                  0 embeddings ver)
                  (nfix (- embeddings count))))
  :induct (repeat-open-induction count embeddings)
  :enable (unmatched-embedding-initiators repeat natp nfix fix)
  :prep-lemmas
  ((defun repeat-open-induction (count open)
     (if (zp count)
         open
       (repeat-open-induction (- count 1)
                              (if (> (nfix open) 0) (- (nfix open) 1) 0))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The conversion of a comment content atom, in two steps:
; the FSI that is put at its start,
; and the PDI and PDF that are put at its end.

(local
 (defund fsi-step (cps ver)
   (b* ((cps (code-point-list-fix cps)))
     (if (and (not (and (consp cps)
                        (equal (car cps) #x2068)))
              (atom-starts-right-to-left-p cps nil ver))
         (cons #x2068 cps)
       cps))))

(local
 (defund closers (cps ver)
   (b* ((pdis (repeat (unmatched-isolate-initiators cps 0 ver) #x2069))
        (pdfs (repeat (unmatched-embedding-initiators (append cps pdis)
                                                      0 0 ver)
                      #x202C)))
     (append pdis pdfs))))

(defrulel code-point-listp-of-fsi-step
  (code-point-listp (fsi-step cps ver))
  :enable fsi-step)

(defrulel consp-of-fsi-step
  (equal (consp (fsi-step cps ver))
         (consp cps))
  :enable fsi-step)

(defrulel fsi-step-under-iff
  (iff (fsi-step cps ver)
       (consp cps))
  :enable fsi-step)

(defrulel has-paragraph-separator-p-of-fsi-step
  (equal (has-paragraph-separator-p (fsi-step cps ver) ver)
         (has-paragraph-separator-p cps ver))
  :enable fsi-step)

(defrulel car-of-fsi-step
  (implies (and (consp cps)
                (not (equal (car (fsi-step cps ver)) #x2068)))
           (equal (car (fsi-step cps ver))
                  (code-point-fix (car cps))))
  :enable fsi-step)

(defrulel fsi-step-of-fsi-step
  (equal (fsi-step (fsi-step cps ver) ver)
         (fsi-step cps ver))
  :enable fsi-step)

(defrulel fsi-step-of-append-of-fsi-step
  (implies (not (atom-starts-right-to-left-p cps2 nil ver))
           (equal (fsi-step (append (fsi-step cps1 ver) cps2) ver)
                  (append (fsi-step cps1 ver)
                          (code-point-list-fix cps2))))
  :enable fsi-step)

(defrulel code-point-listp-of-closers
  (code-point-listp (closers cps ver))
  :enable closers)

(defrulel has-paragraph-separator-p-of-closers
  (not (has-paragraph-separator-p (closers cps ver) ver))
  :enable closers)

(defrulel atom-starts-right-to-left-p-of-closers
  (not (atom-starts-right-to-left-p (closers cps ver) nil ver))
  :enable closers)

(defrulel unmatched-isolate-initiators-of-append-of-closers
  (implies (not (has-paragraph-separator-p cps ver))
           (equal (unmatched-isolate-initiators (append cps (closers cps ver))
                                                0
                                                ver)
                  0))
  :enable closers)

(defrulel unmatched-embedding-initiators-of-append-of-closers
  (implies (not (has-paragraph-separator-p cps ver))
           (equal (unmatched-embedding-initiators
                   (append cps (closers cps ver)) 0 0 ver)
                  0))
  :enable closers)

(defrulel closers-when-closed
  (implies (and (equal (unmatched-isolate-initiators cps 0 ver) 0)
                (equal (unmatched-embedding-initiators cps 0 0 ver) 0)
                (true-listp cps))
           (equal (closers cps ver)
                  nil))
  :enable closers)

(defruledl plain-text-conversion-of-comment-in-two-steps
  (implies (not (has-paragraph-separator-p cps ver))
           (equal (plain-text-conversion-of-comment cps close ver)
                  (if close
                      (append (fsi-step cps ver)
                              (closers (fsi-step cps ver) ver))
                    (fsi-step cps ver))))
  :enable (plain-text-conversion-of-comment fsi-step closers))

; A second conversion of a comment content atom changes nothing,
; if the second one puts the characters at the end
; only when the first one did.

(defrulel plain-text-conversion-of-comment-twice
  (implies (and (not (has-paragraph-separator-p cps ver))
                (implies close2 close1))
           (equal (plain-text-conversion-of-comment
                   (plain-text-conversion-of-comment cps close1 ver)
                   close2
                   ver)
                  (plain-text-conversion-of-comment cps close1 ver)))
  :enable plain-text-conversion-of-comment-in-two-steps)

; The first character of a comment content atom after the conversion
; is not a paragraph separator.

(defrulel car-of-plain-text-conversion-of-comment
  (implies (and (consp cps)
                (not (has-paragraph-separator-p cps ver)))
           (and (consp (plain-text-conversion-of-comment cps close ver))
                (not (equal (bidi-class-kind
                             (code-point-bidi-class
                              (car (plain-text-conversion-of-comment
                                    cps close ver))
                              ver))
                            :paragraph-separator))))
  :enable (plain-text-conversion-of-comment-in-two-steps
           has-paragraph-separator-p)
  :cases ((equal (car (fsi-step cps ver)) #x2068)))

;;;;;;;;;;;;;;;;;;;;

; The test of the end of an atom.

(defrulel atom-ends-right-to-left-p-when-not-consp
  (implies (not (consp cps))
           (not (atom-ends-right-to-left-p cps ver)))
  :enable atom-ends-right-to-left-p)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define conversion-atom-regular-p ((catom conversion-atom-p) (ver versionp))
  :returns (yes/no booleanp)
  :parents (plain-text-conversion-idempotence)
  :short "Check that an atom for the conversion to plain text
          has a code point and no paragraph separator,
          and that a mark can be put before it if it is a whitespace atom,
          in a version of Unicode."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the conditions on each atom of a line
     under which the conversion is proved to be idempotent
     (see @(tsee plain-text-conversion-idempotence)).
     A paragraph separator is a character
     of the bidirectional class @('B').
     This function is this library's own."))
  (b* (((conversion-atom catom) catom)
       ((source-atom atom) catom.atom))
    (and (consp atom.code-points)
         (not (has-paragraph-separator-p atom.code-points ver))
         (or (not (equal (source-atom-kind-kind atom.kind) :whitespace))
             catom.mark-allowed)))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define conversion-atoms-regular-p ((atoms conversion-atom-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :parents (plain-text-conversion-idempotence)
  :short "Check that every atom of a list meets the conditions of
          @(tsee conversion-atom-regular-p), in a version of Unicode."
  (if (endp atoms)
      t
    (and (conversion-atom-regular-p (car atoms) ver)
         (conversion-atoms-regular-p (cdr atoms) ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv conversion-atoms-regular-p
    :hints (("Goal"
             :induct (conversion-atoms-regular-p atoms ver)
             :expand ((:free (ver)
                       (conversion-atoms-regular-p
                        (conversion-atom-list-fix atoms)
                        ver))
                      (:free (ver)
                       (conversion-atoms-regular-p atoms ver)))
             :in-theory (enable conversion-atoms-regular-p)))))

;;;;;;;;;;;;;;;;;;;;

(define conversion-lines-regular-p ((lines conversion-line-listp)
                                    (ver versionp))
  :returns (yes/no booleanp)
  :parents (plain-text-conversion-idempotence)
  :short "Check that every atom of every line of a list
          meets the conditions of @(tsee conversion-atom-regular-p),
          in a version of Unicode."
  (if (endp lines)
      t
    (and (conversion-atoms-regular-p (conversion-line->atoms (car lines))
                                     ver)
         (conversion-lines-regular-p (cdr lines) ver)))
  :hooks nil ; done below

  ///

  (fty::deffixequiv conversion-lines-regular-p
    :hints (("Goal"
             :induct (conversion-lines-regular-p lines ver)
             :expand ((:free (ver)
                       (conversion-lines-regular-p
                        (conversion-line-list-fix lines)
                        ver))
                      (:free (ver)
                       (conversion-lines-regular-p lines ver)))
             :in-theory (enable conversion-lines-regular-p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The parts of the conversion of one atom: whether a character
; that is not a paragraph separator follows the atom; the code points
; of the atom after the marks are taken out and the characters
; of a comment are put; whether a mark is put before the atom;
; the variable Needs_LRM after the atom; and the atom that results.

(local
 (defund conv-followed (atoms terminator ver)
   (b* ((next? (conversion-atoms-next-code-point atoms terminator)))
     (and next?
          (not (equal (bidi-class-kind (code-point-bidi-class next? ver))
                      :paragraph-separator))))))

(local
 (defund conv-whitespace-p (catom)
   (equal (source-atom-kind-kind
           (source-atom->kind (conversion-atom->atom catom)))
          :whitespace)))

(local
 (defund conv-cps (catom followed ver)
   (b* (((source-atom atom) (conversion-atom->atom catom))
        (cps (if (equal (source-atom-kind-kind atom.kind) :whitespace)
                 (remove-implicit-marks atom.code-points)
               atom.code-points)))
     (if (equal (source-atom-kind-kind atom.kind) :comment-content)
         (plain-text-conversion-of-comment cps followed ver)
       cps))))

(local
 (defund conv-insert (catom needs-mark)
   (and needs-mark
        (conversion-atom->mark-allowed catom))))

(local
 (defund conv-needs-mark (catom needs-mark followed ver)
   (or (and needs-mark
            (not (conversion-atom->mark-allowed catom)))
       (and followed
            (atom-ends-right-to-left-p (conv-cps catom followed ver) ver)))))

(local
 (defund conv-atom (catom needs-mark followed ver)
   (b* (((conversion-atom catom) catom)
        ((source-atom atom) catom.atom)
        (cps (conv-cps catom followed ver)))
     (make-conversion-atom
      :atom (make-source-atom
             :code-points (if (and (conv-insert catom needs-mark)
                                   (conv-whitespace-p catom))
                              (cons #x200E cps)
                            cps)
             :kind atom.kind)
      :mark-allowed catom.mark-allowed))))

; Only whether Needs_LRM is set, and whether an atom is followed,
; matter to the parts.

(local
 (defcong iff equal (conv-cps catom followed ver) 2
   :hints (("Goal" :in-theory (enable conv-cps)))))

(local
 (defcong iff equal (conv-insert catom needs-mark) 2
   :hints (("Goal" :in-theory (enable conv-insert)))))

(local
 (defcong iff equal (conv-needs-mark catom needs-mark followed ver) 2
   :hints (("Goal" :in-theory (enable conv-needs-mark)))))

(local
 (defcong iff equal (conv-needs-mark catom needs-mark followed ver) 3
   :hints (("Goal" :in-theory (enable conv-needs-mark)))))

(local
 (defcong iff equal (conv-atom catom needs-mark followed ver) 2
   :hints (("Goal" :in-theory (enable conv-atom)))))

(local
 (defcong iff equal (conv-atom catom needs-mark followed ver) 3
   :hints (("Goal" :in-theory (enable conv-atom)))))

; The whitespace atom that is put before an atom that is not one.

(local
 (defconst *mark-atom*
   (make-conversion-atom
    :atom (make-source-atom :code-points (list #x200E)
                            :kind (source-atom-kind-whitespace))
    :mark-allowed t)))

; The conversion of a list of atoms in terms of those parts.

(defruledl plain-text-conversion-of-atoms-when-not-consp
  (implies (not (consp atoms))
           (and (equal (mv-nth 1 (plain-text-conversion-of-atoms
                                  atoms terminator needs-mark ver))
                       nil)
                (equal (mv-nth 2 (plain-text-conversion-of-atoms
                                  atoms terminator needs-mark ver))
                       (and needs-mark t))))
  :enable plain-text-conversion-of-atoms)

(defruledl plain-text-conversion-of-atoms-when-consp
  (implies (consp atoms)
           (b* ((catom (car atoms))
                (followed (conv-followed (cdr atoms) terminator ver))
                (rest (plain-text-conversion-of-atoms
                       (cdr atoms)
                       terminator
                       (conv-needs-mark catom needs-mark followed ver)
                       ver))
                (new (conv-atom catom needs-mark followed ver)))
             (and (equal (mv-nth 1 (plain-text-conversion-of-atoms
                                    atoms terminator needs-mark ver))
                         (if (and (conv-insert catom needs-mark)
                                  (not (conv-whitespace-p catom)))
                             (list* *mark-atom* new (mv-nth 1 rest))
                           (cons new (mv-nth 1 rest))))
                  (equal (mv-nth 2 (plain-text-conversion-of-atoms
                                    atoms terminator needs-mark ver))
                         (mv-nth 2 rest)))))
  :expand (:free (needs-mark)
           (plain-text-conversion-of-atoms atoms terminator needs-mark ver))
  :enable (conv-followed
           conv-whitespace-p
           conv-cps
           conv-insert
           conv-needs-mark
           conv-atom))

;;;;;;;;;;;;;;;;;;;;

; Facts about the parts.

(defrulel conv-whitespace-p-of-conv-atom
  (equal (conv-whitespace-p (conv-atom catom needs-mark followed ver))
         (conv-whitespace-p catom))
  :enable (conv-whitespace-p conv-atom))

(defrulel conv-insert-of-conv-atom
  (equal (conv-insert (conv-atom catom needs-mark1 followed ver) needs-mark2)
         (conv-insert catom needs-mark2))
  :enable (conv-insert conv-atom))

(defrulel conv-insert-of-nil
  (not (conv-insert catom nil))
  :enable conv-insert)

(defrulel needs-mark-when-conv-insert
  (implies (conv-insert catom needs-mark)
           (and needs-mark
                (conversion-atom->mark-allowed catom)))
  :rule-classes :forward-chaining
  :enable conv-insert)

; The mark atom stays as it is in a second conversion,
; and Needs_LRM is not set after it.

(defrulel conv-atom-of-mark-atom
  (implies needs-mark
           (and (equal (conv-atom *mark-atom* needs-mark followed ver)
                       *mark-atom*)
                (equal (conv-needs-mark *mark-atom* needs-mark followed ver)
                       nil)))
  :enable (conv-atom conv-cps conv-insert conv-needs-mark conv-whitespace-p))

; How "followed" before the conversion of the atoms after an atom
; and "followed" after it are related, where Needs_LRM has the given
; value before those atoms: the second implies the first,
; and they are the same if Needs_LRM is set.

(local
 (defund conv-follow-ok (followed1 followed2 needs-mark)
   (and (implies followed2 followed1)
        (implies needs-mark (iff followed2 followed1)))))

; A second conversion of an atom changes nothing,
; when no separate mark atom was put before it.

(defrulel conv-atom-of-conv-atom-with-same-needs-mark
  (implies (and (conversion-atom-regular-p catom ver)
                (conv-follow-ok
                 followed1
                 followed2
                 (conv-needs-mark catom needs-mark followed1 ver))
                (not (and (conv-insert catom needs-mark)
                          (not (conv-whitespace-p catom)))))
           (and (equal (conv-atom (conv-atom catom needs-mark followed1 ver)
                                  needs-mark
                                  followed2
                                  ver)
                       (conv-atom catom needs-mark followed1 ver))
                (equal (conv-needs-mark
                        (conv-atom catom needs-mark followed1 ver)
                        needs-mark
                        followed2
                        ver)
                       (conv-needs-mark catom needs-mark followed1 ver))))
  :enable (conv-follow-ok
           conv-atom
           conv-cps
           conv-insert
           conv-needs-mark
           conv-whitespace-p
           conversion-atom-regular-p)
  :disable (source-atom-kind-fix-when-whitespace
            source-atom-kind-fix-when-comment-content
            source-atom-kind-fix-when-numeric
            source-atom-kind-fix-when-other))

; The same when a separate mark atom was put before it:
; Needs_LRM is then not set before the atom.

(defrulel conv-atom-of-conv-atom-after-mark-atom
  (implies (and (conversion-atom-regular-p catom ver)
                (conv-follow-ok
                 followed1
                 followed2
                 (conv-needs-mark catom needs-mark followed1 ver))
                needs-mark
                (conversion-atom->mark-allowed catom)
                (not (conv-whitespace-p catom)))
           (and (equal (conv-atom (conv-atom catom needs-mark followed1 ver)
                                  nil
                                  followed2
                                  ver)
                       (conv-atom catom needs-mark followed1 ver))
                (equal (conv-needs-mark
                        (conv-atom catom needs-mark followed1 ver)
                        nil
                        followed2
                        ver)
                       (conv-needs-mark catom needs-mark followed1 ver))))
  :enable (conv-follow-ok
           conv-atom
           conv-cps
           conv-insert
           conv-needs-mark
           conv-whitespace-p
           conversion-atom-regular-p)
  :disable (source-atom-kind-fix-when-whitespace
            source-atom-kind-fix-when-comment-content
            source-atom-kind-fix-when-numeric
            source-atom-kind-fix-when-other))

;;;;;;;;;;;;;;;;;;;;

; The atoms of a line that meet the conditions.

(defrulel conversion-atoms-regular-p-when-consp
  (implies (consp atoms)
           (equal (conversion-atoms-regular-p atoms ver)
                  (and (conversion-atom-regular-p (car atoms) ver)
                       (conversion-atoms-regular-p (cdr atoms) ver))))
  :enable conversion-atoms-regular-p)

; An atom is followed by a character that is not a paragraph separator
; if there is an atom after it.

(defrulel car-of-code-points-under-iff
  (implies (and (code-point-listp cps)
                (consp cps))
           (car cps))
  :enable (code-point-listp code-point-p))

(defrulel conv-followed-when-regular
  (implies (and (conversion-atoms-regular-p atoms ver)
                (consp atoms))
           (conv-followed atoms terminator ver))
  :expand ((conversion-atoms-next-code-point atoms terminator)
           (has-paragraph-separator-p
            (source-atom->code-points (conversion-atom->atom (car atoms)))
            ver))
  :enable (conv-followed conversion-atom-regular-p))

(defrulel conv-followed-of-cons
  (equal (conv-followed (cons catom atoms) terminator ver)
         (b* ((cps (source-atom->code-points (conversion-atom->atom catom))))
           (if (consp cps)
               (not (equal (bidi-class-kind
                            (code-point-bidi-class (car cps) ver))
                           :paragraph-separator))
             (conv-followed atoms terminator ver))))
  :expand (conversion-atoms-next-code-point (cons catom atoms) terminator)
  :enable conv-followed)

(defrulel conv-follow-ok-of-converted-atoms
  (implies (conversion-atoms-regular-p atoms ver)
           (conv-follow-ok
            (conv-followed atoms terminator ver)
            (conv-followed (mv-nth 1 (plain-text-conversion-of-atoms
                                      atoms terminator needs-mark ver))
                           terminator
                           ver)
            needs-mark))
  :cases ((consp atoms))
  :expand ((conversion-atoms-next-code-point atoms terminator)
           (conversion-atoms-next-code-point nil terminator)
           (has-paragraph-separator-p
            (source-atom->code-points (conversion-atom->atom (car atoms)))
            ver))
  :enable (conv-follow-ok
           plain-text-conversion-of-atoms-when-consp
           plain-text-conversion-of-atoms-when-not-consp
           conv-atom
           conv-cps
           conv-insert
           conv-whitespace-p
           conversion-atom-regular-p)
  :disable conv-followed-when-regular
  :prep-lemmas
  ((defrule conv-followed-when-not-consp
     (implies (and (syntaxp (not (equal atoms ''nil)))
                   (not (consp atoms)))
              (equal (conv-followed atoms terminator ver)
                     (conv-followed nil terminator ver)))
     :expand ((conversion-atoms-next-code-point atoms terminator)
              (conversion-atoms-next-code-point nil terminator))
     :enable conv-followed)))

;;;;;;;;;;;;;;;;;;;;

; The induction: Needs_LRM before the atoms after the first one
; is its value after the first one.

(local
 (defun conv-induction (atoms terminator needs-mark ver)
   (declare (xargs :measure (acl2-count atoms)
                   :hints (("Goal" :in-theory (enable o-p o-finp o< nfix)))))
   (if (consp atoms)
       (conv-induction (cdr atoms)
                       terminator
                       (conv-needs-mark (car atoms)
                                        needs-mark
                                        (conv-followed (cdr atoms)
                                                       terminator
                                                       ver)
                                        ver)
                       ver)
     (list atoms terminator needs-mark ver))))

(defrulel plain-text-conversion-of-atoms-twice
  (implies (conversion-atoms-regular-p atoms ver)
           (b* ((new-atoms (mv-nth 1 (plain-text-conversion-of-atoms
                                      atoms terminator needs-mark ver))))
             (and (equal (mv-nth 1 (plain-text-conversion-of-atoms
                                    new-atoms terminator needs-mark ver))
                         new-atoms)
                  (equal (mv-nth 2 (plain-text-conversion-of-atoms
                                    new-atoms terminator needs-mark ver))
                         (mv-nth 2 (plain-text-conversion-of-atoms
                                    atoms terminator needs-mark ver))))))
  :induct (conv-induction atoms terminator needs-mark ver)
  :enable (plain-text-conversion-of-atoms-when-consp
           plain-text-conversion-of-atoms-when-not-consp))

;;;;;;;;;;;;;;;;;;;;

; The explicit directional formatting characters of an atom
; whose effect goes on after the atom.

(local
 (defund conv-open-p (cps ver)
   (or (< 0 (unmatched-isolate-initiators cps 0 ver))
       (< 0 (unmatched-embedding-initiators cps 0 0 ver)))))

(local
 (defund conv-error1 (catom needs-mark ver)
   (b* (((source-atom atom) (conversion-atom->atom catom)))
     (and needs-mark
          (not (conversion-atom->mark-allowed catom))
          (atom-starts-right-to-left-p
           (if (equal (source-atom-kind-kind atom.kind) :whitespace)
               (remove-implicit-marks atom.code-points)
             atom.code-points)
           t
           ver)))))

(defruledl error-of-plain-text-conversion-of-atoms-when-consp
  (implies (consp atoms)
           (b* ((catom (car atoms))
                (followed (conv-followed (cdr atoms) terminator ver)))
             (equal (mv-nth 0 (plain-text-conversion-of-atoms
                               atoms terminator needs-mark ver))
                    (or (conv-error1 catom needs-mark ver)
                        (and followed
                             (conv-open-p (conv-cps catom followed ver) ver))
                        (mv-nth 0 (plain-text-conversion-of-atoms
                                   (cdr atoms)
                                   terminator
                                   (conv-needs-mark catom needs-mark followed
                                                    ver)
                                   ver))))))
  :expand (:free (needs-mark)
           (plain-text-conversion-of-atoms atoms terminator needs-mark ver))
  :enable (conv-followed
           conv-cps
           conv-needs-mark
           conv-open-p
           conv-error1))

(defruledl directional-formatting-warning-p-when-not-consp
  (implies (not (consp atoms))
           (not (directional-formatting-warning-p atoms terminator ver)))
  :enable directional-formatting-warning-p)

(defruledl directional-formatting-warning-p-of-cons
  (equal (directional-formatting-warning-p (cons catom atoms) terminator ver)
         (or (and (conv-followed atoms terminator ver)
                  (conv-open-p (source-atom->code-points
                                (conversion-atom->atom catom))
                               ver))
             (directional-formatting-warning-p atoms terminator ver)))
  :expand (directional-formatting-warning-p (cons catom atoms) terminator ver)
  :enable (conv-followed conv-open-p))

(defrulel conv-open-p-when-not-consp
  (implies (not (consp cps))
           (not (conv-open-p cps ver)))
  :enable conv-open-p)

(defrulel conv-open-p-of-cons-of-mark
  (equal (conv-open-p (cons #x200E cps) ver)
         (conv-open-p cps ver))
  :expand ((:free (open)
            (unmatched-isolate-initiators (cons #x200E cps) open ver))
           (:free (isolates embeddings)
            (unmatched-embedding-initiators (cons #x200E cps)
                                            isolates embeddings ver)))
  :enable (conv-open-p
           bidi-class-isolate-initiator-p
           bidi-class-embedding-initiator-p))

(defrulel code-point-listp-of-conv-cps
  (code-point-listp (conv-cps catom followed ver))
  :enable conv-cps)

(defrulel conv-open-p-of-conv-atom
  (equal (conv-open-p (source-atom->code-points
                       (conversion-atom->atom
                        (conv-atom catom needs-mark followed ver)))
                      ver)
         (conv-open-p (conv-cps catom followed ver) ver))
  :enable conv-atom)

(defrulel conv-followed-of-converted-atoms-when-not-followed
  (implies (and (conversion-atoms-regular-p atoms ver)
                (not (conv-followed atoms terminator ver)))
           (not (conv-followed (mv-nth 1 (plain-text-conversion-of-atoms
                                          atoms terminator needs-mark ver))
                               terminator
                               ver)))
  :cases ((consp atoms))
  :enable plain-text-conversion-of-atoms-when-not-consp
  :prep-lemmas
  ((defrule conv-followed-when-not-consp
     (implies (and (syntaxp (not (equal atoms ''nil)))
                   (not (consp atoms)))
              (equal (conv-followed atoms terminator ver)
                     (conv-followed nil terminator ver)))
     :expand ((conversion-atoms-next-code-point atoms terminator)
              (conversion-atoms-next-code-point nil terminator))
     :enable conv-followed)))

(defrulel conv-followed-when-followed-after-conversion
  (implies (and (conv-followed (mv-nth 1 (plain-text-conversion-of-atoms
                                          atoms terminator needs-mark ver))
                               terminator
                               ver)
                (conversion-atoms-regular-p atoms ver))
           (conv-followed atoms terminator ver))
  :rule-classes :forward-chaining)

(defrulel no-warning-after-plain-text-conversion-of-atoms
  (implies (and (conversion-atoms-regular-p atoms ver)
                (not (mv-nth 0 (plain-text-conversion-of-atoms
                                atoms terminator needs-mark ver))))
           (not (directional-formatting-warning-p
                 (mv-nth 1 (plain-text-conversion-of-atoms
                            atoms terminator needs-mark ver))
                 terminator
                 ver)))
  :induct (conv-induction atoms terminator needs-mark ver)
  :enable (plain-text-conversion-of-atoms-when-consp
           plain-text-conversion-of-atoms-when-not-consp
           error-of-plain-text-conversion-of-atoms-when-consp
           directional-formatting-warning-p-when-not-consp
           directional-formatting-warning-p-of-cons))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection plain-text-conversion-idempotence
  :parents (source-code-plain-text)
  :short "Theorems: the conversion of source code to plain text
          changes nothing in a text that it has converted,
          when each atom of the text meets three conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.2] says that its algorithm is idempotent.
     The first theorem is that statement for the atoms of one line
     (see @(tsee plain-text-conversion-of-atoms)),
     and the second for a list of lines
     (see @(tsee plain-text-conversion-of-lines)):
     the conversion of the converted text gives the converted text again,
     and the same value of the variable @('Needs_LRM') after the line.
     They hold when each atom")
   (xdoc::ul
    (xdoc::li "has at least one code point,")
    (xdoc::li "has no paragraph separator,
               that is, no character of the bidirectional class @('B'),")
    (xdoc::li "and, if it is a whitespace atom,
               can have a mark put before it"))
   (xdoc::p
    "(see @(tsee conversion-atom-regular-p)),
     for every character that ends the line,
     for both values of @('Needs_LRM') before the line,
     and in each supported version.")
   (xdoc::p
    "Each of the three conditions is needed:
     the tests of the library have, for each one,
     a line that meets the two others
     and that a second conversion changes.
     An atom without a code point is not a piece of text.
     [UTS #55, Section 5.2] gives its algorithm for the computer languages
     that allow the marks between their lexical elements,
     and in such a language a mark can be put before white space.
     A paragraph separator in an atom is possible
     in a computer language whose lines do not end at every such character:
     U+001C, U+001D and U+001E have the class @('B')
     and are not line terminators of [UAX #14]
     (see the theorem @('bidi-separators-and-newline-characters')
     of @(see basic-ordering-with-isolates-differences)).
     For the third condition, the line of the tests
     has the same atoms after the two conversions,
     and another value of @('Needs_LRM') after the line.")
   (xdoc::p
    "The errors that the two conversions report can differ.
     The first conversion can report an error for an atom
     that leaves an isolate open
     and is followed only by marks in a whitespace atom;
     it takes the marks out,
     the atom is then followed by the end of its line,
     and the second conversion reports no error for it.
     The tests of the library have such a line.")
   (xdoc::p
    "The two other statements of [UTS #55, Section 5.2],
     about the display of the converted text, are not proved:
     see @(see source-code-plain-text)
     for what is known of them."))

  (defrule plain-text-conversion-of-atoms-idempotent
    (implies (conversion-atoms-regular-p atoms ver)
             (b* (((mv & new-atoms new-needs-mark)
                   (plain-text-conversion-of-atoms atoms
                                                   terminator
                                                   needs-mark
                                                   ver))
                  ((mv & new-atoms2 new-needs-mark2)
                   (plain-text-conversion-of-atoms new-atoms
                                                   terminator
                                                   needs-mark
                                                   ver)))
               (and (equal new-atoms2 new-atoms)
                    (equal new-needs-mark2 new-needs-mark)))))

  (defrule plain-text-conversion-of-lines-idempotent
    (implies (conversion-lines-regular-p lines ver)
             (b* (((mv & new-lines)
                   (plain-text-conversion-of-lines lines needs-mark ver))
                  ((mv & new-lines2)
                   (plain-text-conversion-of-lines new-lines needs-mark ver)))
               (equal new-lines2 new-lines)))
    :induct (plain-text-conversion-of-lines lines needs-mark ver)
    :enable (plain-text-conversion-of-lines
             conversion-lines-regular-p)))

;;;;;;;;;;;;;;;;;;;;

(defsection plain-text-conversion-formatting-diagnostic
  :parents (source-code-plain-text)
  :short "Theorem: after a conversion of source code to plain text
          that reports no error, no explicit directional formatting character
          of an atom has an effect that goes on after the atom,
          when each atom of the line meets three conditions."
  :long
  (xdoc::topstring
   (xdoc::p
    "[UTS #55, Section 5.1.6] says that the algorithm
     of [UTS #55, Section 5.2] includes a diagnostic
     for the explicit directional formatting characters
     whose effect extends across atoms
     (see @(tsee directional-formatting-warning-p)).
     The theorem is about the atoms of one line
     (see @(tsee plain-text-conversion-of-atoms)):
     if the algorithm reports no error for the line,
     then in the line that it gives
     no atom that is followed by a character
     that is not a paragraph separator
     has an isolate initiator without a matching @('PDI'),
     or an embedding initiator, in no isolate,
     without a matching @('PDF').
     The conditions on the atoms are those
     of the theorems that the conversion is idempotent
     (see @(tsee conversion-atom-regular-p)
     and @(see plain-text-conversion-idempotence)),
     and the theorem holds for every character that ends the line,
     for both values of the variable @('Needs_LRM') before the line,
     and in each supported version.")
   (xdoc::p
    "In a comment content atom the algorithm itself
     puts the characters that end the isolates and the embeddings;
     in another atom it reports an error if one is open."))

  (defrule no-directional-formatting-warning-after-conversion
    (implies (conversion-atoms-regular-p atoms ver)
             (b* (((mv error new-atoms &)
                   (plain-text-conversion-of-atoms atoms
                                                   terminator
                                                   needs-mark
                                                   ver)))
               (implies (not error)
                        (not (directional-formatting-warning-p new-atoms
                                                               terminator
                                                               ver)))))))
