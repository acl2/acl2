; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-ordering-theorem")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This book defines a check that is run by hand.  It evaluates,
; on every small line of source code over a few characters,
; the two descriptions that UTS #55 gives of the basic ordering:
; the basic ordering itself [UTS #55, Section 4.1.2]
; (functions basic-ordering-order and basic-ordering-levels)
; and the equivalent isolate insertion [UTS #55, Section 4.1.2.1],
; displayed by the Unicode Bidirectional Algorithm
; (functions basic-ordering-with-isolates-order
; and basic-ordering-with-isolates-levels).
;
; The book ../source-code-ordering-theorem.lisp proves that,
; for every line that meets the conditions isolate-insertion-conditions-p,
; the two descriptions give the same order of the characters,
; and give each character levels of the same parity.  The parity
; of the level is the direction of the character, on which its mirroring
; depends [UAX #9, rule L4].
;
; The check counts the lines for which a statement that is not proved
; holds and fails: the two descriptions give the same order, and levels
; of the same parity, under wider conditions.  The wider conditions
; allow three things that the conditions of the theorems do not:
;
; - an isolate initiator of an atom without its PDI in the atom;
;
; - white space at the end of an atom inside an embedding, an override
;   or an isolate of the atom, when rule L1 gives that white space
;   the paragraph embedding level of the line and the atom displayed alone
;   has the same paragraph embedding level;
;
; - an embedding, an override or an isolate that starts
;   at an embedding level above 119, when rules X1 to X8 give no level
;   above 121 in the atom.
;
; The wider conditions are the function
; isolate-insertion-check-candidate-p below.  They are a candidate
; for a theorem: nothing is proved about them.
; The check also evaluates the two theorems on the same lines.
;
; The lines are made of the eleven characters of *isolate-insertion-check-
; alphabet*.  A line has one atom of at most three characters, two atoms
; of at most two characters each, or three atoms of at most one character
; each; an atom can be empty, and it has any of the four kinds.
; That is 399,472 lines.  Each line is taken with the atoms from left to right
; and from right to left, and with each of the three directions
; of the paragraph of the line with the isolates: 2,396,832 cases.
;
; To run the check for a version, which takes a little over a minute:
;
;   (include-book "kestrel/unicode/tools/isolate-insertion-check"
;                 :dir :system)
;   (unicode::isolate-insertion-check (unicode::version-v18.0.0))
;
; The result is a list of pairs of a keyword and a number:
;
;   :cases                   The cases.
;   :conditions              Those that meet the conditions of the theorems.
;   :conditions-order        Of those, the cases in which the two orders
;                            differ.  The first theorem says
;                            that there is none.
;   :conditions-parity       Of those, the cases in which some character
;                            has levels of different parities.
;                            The second theorem says that there is none.
;   :candidate               The cases that meet the wider conditions.
;   :conditions-only         The cases that meet the conditions
;                            of the theorems and not the wider ones.
;   :candidate-differs       The cases that meet the wider conditions
;                            and in which the orders differ
;                            or some character has levels
;                            of different parities.
;   :others-same             The cases that do not meet the wider conditions
;                            and in which the orders are the same
;                            and so are the parities of the levels.
;   :others-differ           The rest of the cases.
;
; and, under :examples, up to five cases of each of the kinds
; :conditions-order, :conditions-parity, :conditions-only
; and :candidate-differs, each as the list of its kind, its atoms,
; the atom order and the direction of the paragraph.
;
; A second check is on lines with a longer atom, in which an embedding
; or an isolate has room for characters and for white space after them:
;
;   (unicode::isolate-insertion-check-long 5 (unicode::version-v18.0.0))
;
; The first atom of a line has exactly the given number of characters,
; among the nine of *isolate-insertion-check-long-alphabet*,
; and is of the kind other or comment content.  The line has that atom
; alone or followed by one of five atoms, with the atoms in either order
; and with each of the three directions of the paragraph.
; For 4 characters that is 472,392 cases, which take a quarter of a minute;
; for 5 characters it is 4,251,528 cases, which take three minutes.
; The result has the same keys.
;
; The counts for each supported version are in the section "Validation"
; of ../README.md.  When this book is certified, the first check runs
; on 14,496 cases only: the lines of one atom or two atoms
; of at most one character each, and the lines of three empty atoms;
; and the second check runs for 2 characters, on 5,832 cases.

(program)

;;;;;;;;;;;;;;;;;;;; the wider conditions

; The kinds of the bidirectional classes of a list of code points.

(defun isolate-insertion-check-kinds (cps ver)
  (if (endp cps)
      nil
    (cons (bidi-class-kind (code-point-bidi-class (car cps) ver))
          (isolate-insertion-check-kinds (cdr cps) ver))))

(defun isolate-insertion-check-class-kinds (classes)
  (if (endp classes)
      nil
    (cons (bidi-class-kind (car classes))
          (isolate-insertion-check-class-kinds (cdr classes)))))

; The kinds of all the code points of a list of atoms.

(defun isolate-insertion-check-line-kinds (atoms ver)
  (if (endp atoms)
      nil
    (append (isolate-insertion-check-kinds
             (source-atom->code-points (car atoms))
             ver)
            (isolate-insertion-check-line-kinds (cdr atoms) ver))))

; White space or an isolate formatting character.

(defun isolate-insertion-check-white-p (kind)
  (and (member-eq kind '(:white-space
                         :left-to-right-isolate
                         :right-to-left-isolate
                         :first-strong-isolate
                         :pop-directional-isolate))
       t))

; A character that rule X9 removes.

(defun isolate-insertion-check-removed-p (kind)
  (and (member-eq kind '(:right-to-left-embedding
                         :left-to-right-embedding
                         :right-to-left-override
                         :left-to-right-override
                         :pop-directional-format
                         :boundary-neutral))
       t))

; Every PDI has an isolate initiator before it that it ends.

(defun isolate-insertion-check-pdis-matched-p (kinds open)
  (cond ((endp kinds) t)
        ((member-eq (car kinds) '(:left-to-right-isolate
                                  :right-to-left-isolate
                                  :first-strong-isolate))
         (isolate-insertion-check-pdis-matched-p (cdr kinds) (+ 1 open)))
        ((eq (car kinds) :pop-directional-isolate)
         (and (> open 0)
              (isolate-insertion-check-pdis-matched-p (cdr kinds)
                                                      (- open 1))))
        (t (isolate-insertion-check-pdis-matched-p (cdr kinds) open))))

; Everything up to the first segment separator, or to the end,
; is white space, isolate formatting characters or removed characters.

(defun isolate-insertion-check-white-to-separator-p (kinds)
  (cond ((endp kinds) t)
        ((eq (car kinds) :segment-separator) t)
        ((or (isolate-insertion-check-white-p (car kinds))
             (isolate-insertion-check-removed-p (car kinds)))
         (isolate-insertion-check-white-to-separator-p (cdr kinds)))
        (t nil)))

; The number of characters at the end of a list, given in reverse,
; that are white space, isolate formatting characters or removed characters.

(defun isolate-insertion-check-end-length (rev-kinds)
  (if (and (consp rev-kinds)
           (or (isolate-insertion-check-white-p (car rev-kinds))
               (isolate-insertion-check-removed-p (car rev-kinds))))
      (+ 1 (isolate-insertion-check-end-length (cdr rev-kinds)))
    0))

(defun isolate-insertion-check-some-white-p (kinds)
  (and (consp kinds)
       (or (isolate-insertion-check-white-p (car kinds))
           (isolate-insertion-check-some-white-p (cdr kinds)))))

; The white space and the isolate formatting characters of a list
; have the level P after rules X1 to X8, and those rules keep their classes:
; they are in no embedding and in no override.

(defun isolate-insertion-check-end-plain-p (kinds levels new-kinds p)
  (cond ((endp kinds) t)
        ((isolate-insertion-check-white-p (car kinds))
         (and (equal (car levels) p)
              (eq (car new-kinds) (car kinds))
              (isolate-insertion-check-end-plain-p (cdr kinds)
                                                   (cdr levels)
                                                   (cdr new-kinds)
                                                   p)))
        (t (isolate-insertion-check-end-plain-p (cdr kinds)
                                                (cdr levels)
                                                (cdr new-kinds)
                                                p))))

; The wider conditions on each atom of a line,
; PL being the paragraph embedding level of the line with the isolates.
; The level of an atom is its paragraph embedding level
; when it is displayed alone, and its end is its last characters
; that are white space, isolate formatting characters or removed characters.
;
; - The atom has no paragraph separator.
; - Rules X1 to X8 give no level above 121 in the atom displayed alone.
;   In the line the atom is inside two isolates, where its levels are
;   higher by two or by four, and the algorithm has no level above 125.
;   The line with 61 embeddings of the theorem
;   basic-ordering-with-isolates-differences meets the other conditions,
;   and its two orders differ.
; - Each PDI of the atom ends an isolate that starts in the atom.
; - If the atom has a segment separator, its level is PL.
; - If the end of the atom has white space or an isolate formatting
;   character: when only such characters and removed characters follow
;   in the next atoms, up to a segment separator or to the end of the line,
;   the level of the atom is PL; otherwise that white space
;   and those isolate formatting characters are in no embedding
;   and in no override of the atom.

(defun isolate-insertion-check-highest (levels)
  (if (endp levels)
      0
    (max (nfix (car levels))
         (isolate-insertion-check-highest (cdr levels)))))

(defun isolate-insertion-check-candidate-atoms-p (atoms order ver pl)
  (if (endp atoms)
      t
    (b* ((item (car atoms))
         (cps (source-atom->code-points item))
         (classes (bidi-char-list-classes
                   (code-points-to-bidi-chars cps ver)))
         (kinds (isolate-insertion-check-class-kinds classes))
         (p (source-atom-paragraph-level item order ver))
         (n (isolate-insertion-check-end-length (rev kinds)))
         (start (- (len kinds) n))
         (end-kinds (nthcdr start kinds))
         ((mv levels new-classes) (bidi-explicit-levels classes p))
         (white-after (isolate-insertion-check-white-to-separator-p
                       (isolate-insertion-check-line-kinds (cdr atoms)
                                                           ver))))
      (and (not (member-eq :paragraph-separator kinds))
           (<= (isolate-insertion-check-highest levels) 121)
           (isolate-insertion-check-pdis-matched-p kinds 0)
           (or (not (member-eq :segment-separator kinds))
               (equal p pl))
           (or (not (isolate-insertion-check-some-white-p end-kinds))
               (if white-after
                   (equal p pl)
                 (isolate-insertion-check-end-plain-p
                  end-kinds
                  (nthcdr start levels)
                  (nthcdr start
                          (isolate-insertion-check-class-kinds new-classes))
                  p)))
           (isolate-insertion-check-candidate-atoms-p (cdr atoms)
                                                      order
                                                      ver
                                                      pl)))))

; The wider conditions on a line: the conditions on its atoms,
; and the paragraph embedding level of the line with the isolates
; is the level of the atom order, unless the line has no segment separator
; and no white space or isolate formatting character at its end.

(defun isolate-insertion-check-candidate-p (atoms order direction ver)
  (b* ((line (basic-ordering-with-isolates atoms order ver))
       (pl (bidi-paragraph-embedding-level
            (code-points-to-bidi-chars line ver)
            direction))
       (kinds (isolate-insertion-check-line-kinds atoms ver))
       (n (isolate-insertion-check-end-length (rev kinds))))
    (and (isolate-insertion-check-candidate-atoms-p atoms order ver pl)
         (or (equal pl (atom-order-level order))
             (and (not (member-eq :segment-separator kinds))
                  (not (isolate-insertion-check-some-white-p
                        (nthcdr (- (len kinds) n) kinds))))))))

;;;;;;;;;;;;;;;;;;;; one case

(defun isolate-insertion-check-parities (levels)
  (if (endp levels)
      nil
    (cons (and (car levels)
               (mod (car levels) 2))
          (isolate-insertion-check-parities (cdr levels)))))

(defun isolate-insertion-check-add (key counts)
  (cond ((endp counts) nil)
        ((eq (caar counts) key)
         (cons (cons key (+ 1 (cdar counts)))
               (cdr counts)))
        (t (cons (car counts)
                 (isolate-insertion-check-add key (cdr counts))))))

(defun isolate-insertion-check-add-example (example counts)
  (cond ((endp counts) nil)
        ((eq (caar counts) :examples)
         (cons (cons :examples (cons example (cdar counts)))
               (cdr counts)))
        (t (cons (car counts)
                 (isolate-insertion-check-add-example example
                                                      (cdr counts))))))

(defun isolate-insertion-check-examples-of (key examples)
  (cond ((endp examples) 0)
        ((eq (car (car examples)) key)
         (+ 1 (isolate-insertion-check-examples-of key (cdr examples))))
        (t (isolate-insertion-check-examples-of key (cdr examples)))))

; Count a case of a kind of which examples are kept.

(defun isolate-insertion-check-note (key atoms order direction counts)
  (b* ((counts (isolate-insertion-check-add key counts))
       (examples (cdr (assoc-eq :examples counts))))
    (if (< (isolate-insertion-check-examples-of key examples) 5)
        (isolate-insertion-check-add-example
         (list key atoms order direction)
         counts)
      counts)))

(defun isolate-insertion-check-case (atoms order direction ver counts)
  (b* ((conditions (isolate-insertion-conditions-p atoms order direction ver))
       (candidate (isolate-insertion-check-candidate-p atoms
                                                       order
                                                       direction
                                                       ver))
       (same-order
        (equal (basic-ordering-order atoms order ver)
               (basic-ordering-with-isolates-order atoms
                                                   order
                                                   direction
                                                   ver)))
       (same-parity
        (equal (isolate-insertion-check-parities
                (basic-ordering-levels atoms order ver))
               (isolate-insertion-check-parities
                (basic-ordering-with-isolates-levels atoms
                                                     order
                                                     direction
                                                     ver))))
       (same (and same-order same-parity))
       (counts (isolate-insertion-check-add :cases counts))
       (counts (if conditions
                   (isolate-insertion-check-add :conditions counts)
                 counts))
       (counts (if (and conditions (not same-order))
                   (isolate-insertion-check-note :conditions-order
                                                 atoms order direction counts)
                 counts))
       (counts (if (and conditions (not same-parity))
                   (isolate-insertion-check-note :conditions-parity
                                                 atoms order direction counts)
                 counts))
       (counts (if (and conditions (not candidate))
                   (isolate-insertion-check-note :conditions-only
                                                 atoms order direction counts)
                 counts)))
    (cond ((and candidate same)
           (isolate-insertion-check-add :candidate counts))
          (candidate
           (isolate-insertion-check-note
            :candidate-differs
            atoms order direction
            (isolate-insertion-check-add :candidate counts)))
          (same (isolate-insertion-check-add :others-same counts))
          (t (isolate-insertion-check-add :others-differ counts)))))

; The two atom orders, each with the three directions of the paragraph.

(defconst *isolate-insertion-check-configurations*
  (list (cons (atom-order-left-to-right) (paragraph-direction-first-strong))
        (cons (atom-order-right-to-left) (paragraph-direction-first-strong))
        (cons (atom-order-left-to-right) (paragraph-direction-left-to-right))
        (cons (atom-order-right-to-left) (paragraph-direction-left-to-right))
        (cons (atom-order-left-to-right) (paragraph-direction-right-to-left))
        (cons (atom-order-right-to-left)
              (paragraph-direction-right-to-left))))

(defun isolate-insertion-check-line (atoms configurations ver counts)
  (if (endp configurations)
      counts
    (isolate-insertion-check-line
     atoms
     (cdr configurations)
     ver
     (isolate-insertion-check-case atoms
                                   (caar configurations)
                                   (cdar configurations)
                                   ver
                                   counts))))

;;;;;;;;;;;;;;;;;;;; the lines

; The letter a (class L), U+05D0 HEBREW LETTER ALEF (R), the space (WS),
; the tab (S), the digit 1 (EN), U+2066 LEFT-TO-RIGHT ISOLATE (LRI),
; U+2067 RIGHT-TO-LEFT ISOLATE (RLI), U+2069 POP DIRECTIONAL ISOLATE (PDI),
; U+202B RIGHT-TO-LEFT EMBEDDING (RLE),
; U+202C POP DIRECTIONAL FORMATTING (PDF),
; and the left parenthesis (ON, an opening bracket).

(defconst *isolate-insertion-check-alphabet*
  '(#x0061 #x05D0 #x0020 #x0009 #x0031 #x2066 #x2067 #x2069 #x202B #x202C
    #x0028))

; All the lists of N elements of ALPHABET, and of at most N elements.

(defun isolate-insertion-check-extend-all (lists element)
  (if (endp lists)
      nil
    (cons (cons element (car lists))
          (isolate-insertion-check-extend-all (cdr lists) element))))

(defun isolate-insertion-check-extend-each (lists alphabet)
  (if (endp alphabet)
      nil
    (append (isolate-insertion-check-extend-all lists (car alphabet))
            (isolate-insertion-check-extend-each lists (cdr alphabet)))))

(defun isolate-insertion-check-lists-of-length (n alphabet)
  (if (zp n)
      (list nil)
    (isolate-insertion-check-extend-each
     (isolate-insertion-check-lists-of-length (- n 1) alphabet)
     alphabet)))

(defun isolate-insertion-check-lists-up-to (n alphabet)
  (if (zp n)
      (list nil)
    (append (isolate-insertion-check-lists-up-to (- n 1) alphabet)
            (isolate-insertion-check-lists-of-length n alphabet))))

; The atoms of at most N characters, of the four kinds.

(defun isolate-insertion-check-atoms-of-kind (cps-lists kind)
  (if (endp cps-lists)
      nil
    (cons (make-source-atom :code-points (car cps-lists) :kind kind)
          (isolate-insertion-check-atoms-of-kind (cdr cps-lists) kind))))

(defun isolate-insertion-check-atoms (n)
  (b* ((cps-lists (isolate-insertion-check-lists-up-to
                   n
                   *isolate-insertion-check-alphabet*)))
    (append (isolate-insertion-check-atoms-of-kind
             cps-lists
             (source-atom-kind-other))
            (isolate-insertion-check-atoms-of-kind
             cps-lists
             (source-atom-kind-whitespace))
            (isolate-insertion-check-atoms-of-kind
             cps-lists
             (source-atom-kind-numeric))
            (isolate-insertion-check-atoms-of-kind
             cps-lists
             (source-atom-kind-comment-content)))))

; The lines of one atom, of two atoms and of three atoms.

(defun isolate-insertion-check-lines-1 (firsts ver counts)
  (if (endp firsts)
      counts
    (isolate-insertion-check-lines-1
     (cdr firsts)
     ver
     (isolate-insertion-check-line (list (car firsts))
                                   *isolate-insertion-check-configurations*
                                   ver
                                   counts))))

(defun isolate-insertion-check-lines-2-from (first seconds ver counts)
  (if (endp seconds)
      counts
    (isolate-insertion-check-lines-2-from
     first
     (cdr seconds)
     ver
     (isolate-insertion-check-line (list first (car seconds))
                                   *isolate-insertion-check-configurations*
                                   ver
                                   counts))))

(defun isolate-insertion-check-lines-2 (firsts seconds ver counts)
  (if (endp firsts)
      counts
    (isolate-insertion-check-lines-2
     (cdr firsts)
     seconds
     ver
     (isolate-insertion-check-lines-2-from (car firsts) seconds ver counts))))

(defun isolate-insertion-check-lines-3-from (first second thirds ver counts)
  (if (endp thirds)
      counts
    (isolate-insertion-check-lines-3-from
     first
     second
     (cdr thirds)
     ver
     (isolate-insertion-check-line (list first second (car thirds))
                                   *isolate-insertion-check-configurations*
                                   ver
                                   counts))))

(defun isolate-insertion-check-lines-3-with (first seconds thirds ver counts)
  (if (endp seconds)
      counts
    (isolate-insertion-check-lines-3-with
     first
     (cdr seconds)
     thirds
     ver
     (isolate-insertion-check-lines-3-from first
                                           (car seconds)
                                           thirds
                                           ver
                                           counts))))

(defun isolate-insertion-check-lines-3 (firsts seconds thirds ver counts)
  (if (endp firsts)
      counts
    (isolate-insertion-check-lines-3
     (cdr firsts)
     seconds
     thirds
     ver
     (isolate-insertion-check-lines-3-with (car firsts)
                                           seconds
                                           thirds
                                           ver
                                           counts))))

;;;;;;;;;;;;;;;;;;;; the check

; The check on the lines of one atom of at most N1 characters,
; of two atoms of at most N2 characters each,
; and of three atoms of at most N3 characters each.

(defun isolate-insertion-check-with (n1 n2 n3 ver)
  (b* ((atoms1 (isolate-insertion-check-atoms n1))
       (atoms2 (isolate-insertion-check-atoms n2))
       (atoms3 (isolate-insertion-check-atoms n3))
       (counts '((:cases . 0)
                 (:conditions . 0)
                 (:conditions-order . 0)
                 (:conditions-parity . 0)
                 (:candidate . 0)
                 (:conditions-only . 0)
                 (:candidate-differs . 0)
                 (:others-same . 0)
                 (:others-differ . 0)
                 (:examples . nil)))
       (counts (isolate-insertion-check-lines-1 atoms1 ver counts))
       (counts (isolate-insertion-check-lines-2 atoms2 atoms2 ver counts)))
    (isolate-insertion-check-lines-3 atoms3 atoms3 atoms3 ver counts)))

(defun isolate-insertion-check (ver)
  (isolate-insertion-check-with 3 2 1 ver))

; When the book is certified: the lines of one atom or two atoms
; of at most one character each, and of three empty atoms,
; in the newest version.

(assert-event
 (b* ((counts (isolate-insertion-check-with 1 1 0 (version-v18.0.0))))
   (and (equal (cdr (assoc-eq :cases counts)) 14496)
        (equal (cdr (assoc-eq :conditions-order counts)) 0)
        (equal (cdr (assoc-eq :conditions-parity counts)) 0)
        (equal (cdr (assoc-eq :conditions-only counts)) 0)
        (equal (cdr (assoc-eq :candidate-differs counts)) 0))))

;;;;;;;;;;;;;;;;;;;; the check on lines with a longer atom

; The letter a (class L), U+05D0 HEBREW LETTER ALEF (R), the space (WS),
; the digit 1 (EN), U+2066 LEFT-TO-RIGHT ISOLATE (LRI),
; U+2067 RIGHT-TO-LEFT ISOLATE (RLI), U+2069 POP DIRECTIONAL ISOLATE (PDI),
; U+202B RIGHT-TO-LEFT EMBEDDING (RLE)
; and U+202C POP DIRECTIONAL FORMATTING (PDF).

(defconst *isolate-insertion-check-long-alphabet*
  '(#x0061 #x05D0 #x0020 #x0031 #x2066 #x2067 #x2069 #x202B #x202C))

; What follows the first atom: nothing, a letter of either direction,
; a space, a tab, or a comment that starts with a space.

(defconst *isolate-insertion-check-long-rests*
  (list nil
        (list (make-source-atom :code-points '(#x0061)
                                :kind (source-atom-kind-other)))
        (list (make-source-atom :code-points '(#x05D0)
                                :kind (source-atom-kind-other)))
        (list (make-source-atom :code-points '(#x0020)
                                :kind (source-atom-kind-whitespace)))
        (list (make-source-atom :code-points '(#x0009)
                                :kind (source-atom-kind-whitespace)))
        (list (make-source-atom :code-points '(#x0020 #x05D0)
                                :kind (source-atom-kind-comment-content)))))

(defun isolate-insertion-check-long-rests (first rests ver counts)
  (if (endp rests)
      counts
    (isolate-insertion-check-long-rests
     first
     (cdr rests)
     ver
     (isolate-insertion-check-line (cons first (car rests))
                                   *isolate-insertion-check-configurations*
                                   ver
                                   counts))))

(defun isolate-insertion-check-long-firsts (firsts ver counts)
  (if (endp firsts)
      counts
    (isolate-insertion-check-long-firsts
     (cdr firsts)
     ver
     (isolate-insertion-check-long-rests (car firsts)
                                         *isolate-insertion-check-long-rests*
                                         ver
                                         counts))))

(defun isolate-insertion-check-long (n ver)
  (b* ((cps-lists (isolate-insertion-check-lists-of-length
                   n
                   *isolate-insertion-check-long-alphabet*))
       (firsts (append (isolate-insertion-check-atoms-of-kind
                        cps-lists
                        (source-atom-kind-other))
                       (isolate-insertion-check-atoms-of-kind
                        cps-lists
                        (source-atom-kind-comment-content)))))
    (isolate-insertion-check-long-firsts
     firsts
     ver
     '((:cases . 0)
       (:conditions . 0)
       (:conditions-order . 0)
       (:conditions-parity . 0)
       (:candidate . 0)
       (:conditions-only . 0)
       (:candidate-differs . 0)
       (:others-same . 0)
       (:others-differ . 0)
       (:examples . nil)))))

; When the book is certified: a first atom of 2 characters,
; in the newest version.

(assert-event
 (b* ((counts (isolate-insertion-check-long 2 (version-v18.0.0))))
   (and (equal (cdr (assoc-eq :cases counts)) 5832)
        (equal (cdr (assoc-eq :conditions-order counts)) 0)
        (equal (cdr (assoc-eq :conditions-parity counts)) 0)
        (equal (cdr (assoc-eq :conditions-only counts)) 0)
        (equal (cdr (assoc-eq :candidate-differs counts)) 0))))

;;;;;;;;;;;;;;;;;;;; the depth of the embeddings

; The line with 61 embeddings in an atom, whose two orders differ,
; does not meet the wider conditions, and the line with 60 does.

(assert-event
 (b* ((ver (version-v18.0.0))
      (order (atom-order-left-to-right))
      (direction (paragraph-direction-first-strong))
      (line60 (list (make-source-atom
                     :code-points (append (repeat 60 #x202B)
                                          '(#x202A #x0061 #x0020 #x05D0))
                     :kind (source-atom-kind-other))))
      (line61 (list (make-source-atom
                     :code-points (append (repeat 61 #x202B)
                                          '(#x202A #x0061 #x0020 #x05D0))
                     :kind (source-atom-kind-other)))))
   (and (isolate-insertion-check-candidate-p line60 order direction ver)
        (equal (basic-ordering-order line60 order ver)
               (basic-ordering-with-isolates-order line60 order direction ver))
        (not (isolate-insertion-check-candidate-p line61 order direction ver))
        (not (equal (basic-ordering-order line61 order ver)
                    (basic-ordering-with-isolates-order line61
                                                        order
                                                        direction
                                                        ver))))))
