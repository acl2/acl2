; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "../syntax/source-units")

(include-book "kestrel/unicode/line-boundaries" :dir :system)
(include-book "kestrel/unicode/source-code-plain-text" :dir :system)
(include-book "std/util/defmapappend" :dir :system)
(include-book "std/util/defprojection" :dir :system)

(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/len" :dir :system))
(local (include-book "kestrel/lists-light/nthcdr" :dir :system))
(local (include-book "kestrel/lists-light/prefixp" :dir :system))
(local (include-book "kestrel/lists-light/take" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display-lines
  :parents (display)
  :short "The lines and the atoms of a source unit,
          as the display of source code takes them."
  :long
  (xdoc::topstring
   (xdoc::p
    "Unicode Technical Standard #55, Unicode Source Code Handling
     (UTS #55), says how source code with text
     that runs from right to left is to be displayed.
     Its Section 4.1.1 cuts each line of the code into <i>atoms</i>,
     which are displayed one after the other, each as a whole:
     runs of white space, the delimiters of comments and of strings,
     the text of a comment or of a string on a line,
     and each other token.
     The Unicode library has the atoms,
     and what UTS #55 does with them, for any language
     (see @(tsee unicode::source-atom)
     and @(tsee unicode::conversion-atom)).
     This book gives the atoms of Rust:
     @(tsee source-unit-display-lines) cuts
     the lexemes of a source unit (see @(see source-units))
     into lines and atoms.")
   (xdoc::p
    "The text is the text of the source unit, which is what is lexed:
     each carriage return followed by a line feed in the file
     is one line feed there.
     A line ends at each newline character of that text
     (see @(tsee unicode::newline-character-p)), wherever it is,
     also in a comment or in a string:
     UTS #55, Section 4.1.1, takes every hard line break
     as the end of a line, whether or not the language does.
     Each newline character ends a line by itself.
     So a carriage return followed by a line feed in the text,
     which is left of two carriage returns and a line feed in the file,
     is two ends of lines, as it is in the file.")
   (xdoc::p
    "Each lexeme is cut as follows.
     The first atom of a lexeme can have a mark before it
     (see below) unless this table says otherwise;
     no other atom of a lexeme can.")
   (xdoc::ul
    (xdoc::li
     "White space: whitespace atoms.
      In Rust, U+200E LEFT-TO-RIGHT MARK
      and U+200F RIGHT-TO-LEFT MARK are white space.
      A mark can be put before each of these atoms.")
    (xdoc::li
     "A comment, and a doc comment, which is a token:
      the opening delimiter (two characters, three for a doc comment),
      the comment content atoms, one for each line of its text,
      and the closing delimiter of a block comment.
      A block comment inside a block comment
      is part of its text.")
    (xdoc::li
     "A string literal of any kind and a character or byte literal:
      the opening delimiter, with its prefix and,
      for a raw string, its number signs;
      one atom for each line of the text;
      the closing delimiter, with its number signs;
      and the suffix, if there is one.")
    (xdoc::li
     "A number: one numeric atom if its suffix is ASCII or absent,
      as in @('1u8').
      If the suffix has another character,
      the number is the numeric atom and the suffix is an atom after it:
      a numeric atom is written with digits
      and letters of the Basic Latin block
      (see @(tsee unicode::source-atom-kind)).")
    (xdoc::li
     "Any other token, which is an identifier, a keyword, a lifetime,
      a punctuation or a bracket: one atom.")
    (xdoc::li
     "A shebang: an atom for @('#!')
      and a comment content atom for the rest.
      No mark can be put before either."))
   (xdoc::p
    "No atom is empty: an empty comment, an empty string
     and a line without characters have no atom for their text.")
   (xdoc::p
    "The <i>mark</i> is U+200E, which the conversion to plain text
     of UTS #55, Section 5.2, puts before an atom
     where that does not change the program
     (see @(tsee unicode::conversion-atom)).
     In Rust it is white space, so it can be put between two lexemes,
     with one exception:
     after a dot that directly follows an integer literal
     without a suffix.
     There the mark changes the tokens:
     @('1.max(2)') has an integer, a dot and an identifier,
     and with white space after the dot
     it has the floating-point number @('1.').
     So the first atom of the lexeme after such a dot
     cannot have a mark before it.
     Inside a lexeme a mark would be part of a comment,
     of a literal or of a token,
     so no atom but the first of a lexeme can have a mark before it.
     Since a line comment has no atom after its text,
     no mark can be put at its end.
     The tests of this book have the lines
     that show the exception, with what rustc does with each.")
   (xdoc::p
    "Each atom and each line has its span in the text.
     The lines are made in two steps.
     The lexemes are cut into <i>chunks</i>
     (see @(tsee display-chunk)): the atoms
     and the newline characters, each with its span,
     in the order of the text.
     Then the chunks are put into lines.
     The theorems of this book are:")
   (xdoc::ul
    (xdoc::li
     "The lines of a well-formed source unit give back its text
      (@(tsee display-line-list-code-points-of-source-unit-display-lines)).")
    (xdoc::li
     "No atom is empty and no atom has a newline character
      (@(tsee display-line-list-wfp-of-source-unit-display-lines)).")
    (xdoc::li
     "The boundaries of the tokens, and of the other lexemes,
      are boundaries of atoms.
      The chunks made of one lexeme
      have the code points of that lexeme
      (the theorem
      @('display-chunk-list-code-points-of-lexeme-display-chunks')
      of @(tsee lexeme-display-chunks)),
      and the lines have the chunks of the lexemes,
      one after the other, as they are
      (@(tsee display-line-list-texts-of-display-chunks-to-lines)).")
    (xdoc::li
     "Each line of a well-formed source unit, with its terminator,
      and each atom of each line
      are in the text of the unit where their spans say
      (@(tsee display-line-list-located-p-of-source-unit-display-lines)).")
    (xdoc::li
     "The spans of the lines of a well-formed source unit tile its text:
      the first line starts at offset 0,
      each line starts where the line before it ends,
      and the last line ends at the end of the text
      (@(tsee display-line-list-tiles-p-of-source-unit-display-lines)).")))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Atoms and lines.

(fty::defprod display-atom
  :short "Fixtype of the atoms of a source unit:
          an atom of the Unicode library and its span."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first component has the code points of the atom, its kind,
     and whether a mark can be put before it
     (see @(tsee unicode::conversion-atom)).
     The span says where the atom is in the text of the source unit."))
  ((atom unicode::conversion-atom)
   (span span))
  :pred display-atomp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist display-atom-list
  :short "Fixtype of lists of atoms of a source unit."
  :elt-type display-atom
  :true-listp t
  :elementp-of-nil nil
  :pred display-atom-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::defprod display-line
  :short "Fixtype of the lines of a source unit:
          the atoms of a line, its terminator, and its span."
  :long
  (xdoc::topstring
   (xdoc::p
    "The terminator is the newline character that ends the line;
     there is none if the text ends without one.
     The span is that of the atoms and of the terminator."))
  ((atoms display-atom-list)
   (terminator unicode::code-point-option)
   (span span))
  :pred display-linep)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist display-line-list
  :short "Fixtype of lists of lines of a source unit."
  :elt-type display-line
  :true-listp t
  :elementp-of-nil nil
  :pred display-line-listp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The code points of atoms and of lines.

(define display-atom-code-points ((atom display-atomp))
  :returns (cps unicode::code-point-listp)
  :short "Code points of an atom of a source unit."
  (unicode::source-atom->code-points
   (unicode::conversion-atom->atom (display-atom->atom atom))))

;;;;;;;;;;;;;;;;;;;;

(std::defmapappend display-atom-list-code-points (x)
  (display-atom-code-points x)
  :short "Code points of a list of atoms, one after the other."
  :guard (display-atom-listp x))

(defrule code-point-listp-of-display-atom-list-code-points
  (unicode::code-point-listp (display-atom-list-code-points x))
  :induct (display-atom-list-code-points x)
  :enable display-atom-list-code-points)

;;;;;;;;;;;;;;;;;;;;

(std::defprojection display-atom-list-texts (x)
  (display-atom-code-points x)
  :short "Code points of each atom of a list."
  :guard (display-atom-listp x))

;;;;;;;;;;;;;;;;;;;;

(define display-line-code-points ((line display-linep))
  :returns (cps unicode::code-point-listp)
  :short "Code points of a line, with its terminator."
  (b* (((display-line line)))
    (append (display-atom-list-code-points line.atoms)
            (and line.terminator
                 (list (unicode::code-point-fix line.terminator))))))

;;;;;;;;;;;;;;;;;;;;

(std::defmapappend display-line-list-code-points (x)
  (display-line-code-points x)
  :short "Code points of a list of lines, one after the other."
  :guard (display-line-listp x))

;;;;;;;;;;;;;;;;;;;;

(define display-line-texts ((line display-linep))
  :returns (texts true-listp :rule-classes :type-prescription)
  :short "Code points of each atom of a line, and of its terminator."
  (b* (((display-line line)))
    (append (display-atom-list-texts line.atoms)
            (and line.terminator
                 (list (list (unicode::code-point-fix line.terminator)))))))

;;;;;;;;;;;;;;;;;;;;

(std::defmapappend display-line-list-texts (x)
  (display-line-texts x)
  :short "Code points of each atom and of each terminator
          of a list of lines, in the order of the text."
  :guard (display-line-listp x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Atoms that are not empty and have no newline character.

(std::deflist display-newline-free-p (x)
  (unicode::newline-character-p x)
  :short "Check that a list of code points has no newline character."
  :negatedp t
  :guard (unicode::code-point-listp x))

;;;;;;;;;;;;;;;;;;;;

(define display-atom-wfp ((atom display-atomp))
  :returns (yes/no booleanp)
  :short "Check that an atom is not empty and has no newline character."
  (b* ((cps (display-atom-code-points atom)))
    (and (consp cps)
         (display-newline-free-p cps))))

;;;;;;;;;;;;;;;;;;;;

(std::deflist display-atom-list-wfp (x)
  (display-atom-wfp x)
  :short "Check that no atom of a list is empty
          or has a newline character."
  :guard (display-atom-listp x)
  :elementp-of-nil nil)

;;;;;;;;;;;;;;;;;;;;

(define display-line-wfp ((line display-linep))
  :returns (yes/no booleanp)
  :short "Check that no atom of a line is empty
          or has a newline character."
  (display-atom-list-wfp (display-line->atoms line)))

;;;;;;;;;;;;;;;;;;;;

(std::deflist display-line-list-wfp (x)
  (display-line-wfp x)
  :short "Check that no atom of a list of lines is empty
          or has a newline character."
  :guard (display-line-listp x)
  :elementp-of-nil t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Chunks: the atoms and the newline characters of a text, in its order.

(fty::deftagsum display-chunk
  :short "Fixtype of the chunks of a source unit:
          an atom, or a newline character with its span."
  :long
  (xdoc::topstring
   (xdoc::p
    "The chunks of a text are its atoms and its newline characters,
     in the order of the text.
     They are made of the lexemes, one lexeme after the other,
     and then put into lines (see @(tsee display-chunks-to-lines))."))
  (:atom ((atom display-atom)))
  (:newline ((code-point unicode::code-point)
             (span span)))
  :pred display-chunkp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist display-chunk-list
  :short "Fixtype of lists of chunks of a source unit."
  :elt-type display-chunk
  :true-listp t
  :elementp-of-nil nil
  :pred display-chunk-listp)

;;;;;;;;;;;;;;;;;;;;

(defrulel natp-when-code-point-p
  (implies (unicode::code-point-p x)
           (natp x))
  :enable unicode::code-point-p)

(defrule natp-of-display-chunk-newline->code-point
  (natp (display-chunk-newline->code-point chunk))
  :rule-classes :type-prescription)

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-code-points ((chunk display-chunkp))
  :returns (cps unicode::code-point-listp)
  :short "Code points of a chunk."
  (display-chunk-case
   chunk
   :atom (display-atom-code-points chunk.atom)
   :newline (list chunk.code-point)))

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-span ((chunk display-chunkp))
  :returns (span spanp)
  :short "Span of a chunk."
  (display-chunk-case
   chunk
   :atom (display-atom->span chunk.atom)
   :newline chunk.span))

;;;;;;;;;;;;;;;;;;;;

(std::defmapappend display-chunk-list-code-points (x)
  (display-chunk-code-points x)
  :short "Code points of a list of chunks, one after the other."
  :guard (display-chunk-listp x))

(defrule code-point-listp-of-display-chunk-list-code-points
  (unicode::code-point-listp (display-chunk-list-code-points x))
  :induct (display-chunk-list-code-points x)
  :enable display-chunk-list-code-points)

(defruledl display-chunk-list-code-points-when-consp
  (implies (consp x)
           (equal (display-chunk-list-code-points x)
                  (append (display-chunk-code-points (car x))
                          (display-chunk-list-code-points (cdr x)))))
  :enable display-chunk-list-code-points)

;;;;;;;;;;;;;;;;;;;;

(std::defprojection display-chunk-list-texts (x)
  (display-chunk-code-points x)
  :short "Code points of each chunk of a list."
  :guard (display-chunk-listp x))

(defruledl display-chunk-list-texts-when-consp
  (implies (consp x)
           (equal (display-chunk-list-texts x)
                  (cons (display-chunk-code-points (car x))
                        (display-chunk-list-texts (cdr x)))))
  :enable display-chunk-list-texts)

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-wfp ((chunk display-chunkp))
  :returns (yes/no booleanp)
  :short "Check that a chunk, if it is an atom,
          is not empty and has no newline character."
  (display-chunk-case
   chunk
   :atom (display-atom-wfp chunk.atom)
   :newline t))

;;;;;;;;;;;;;;;;;;;;

(std::deflist display-chunk-list-wfp (x)
  (display-chunk-wfp x)
  :short "Check that no atom among the chunks of a list
          is empty or has a newline character."
  :guard (display-chunk-listp x)
  :elementp-of-nil nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The chunks of a piece of a lexeme.

(define display-run-length ((cps unicode::code-point-listp) (n natp))
  :returns (m natp)
  :short "Number of code points of a list before its first newline character,
          added to a number."
  (b* ((cps (unicode::code-point-list-fix cps))
       (n (nfix n))
       ((when (or (endp cps)
                  (unicode::newline-character-p (car cps))))
        n))
    (display-run-length (cdr cps) (1+ n)))
  :measure (len cps))

;;;;;;;;;;;;;;;;;;;;

(defrulel take-of-1+-when-consp
  (implies (and (consp x)
                (natp k))
           (equal (take (+ 1 k) x)
                  (cons (car x) (take k (cdr x)))))
  :enable (nfix fix)
  :expand (take (+ 1 k) x))

(defrulel nthcdr-of-1+-when-consp
  (implies (and (consp x)
                (natp k))
           (equal (nthcdr (+ 1 k) x)
                  (nthcdr k (cdr x))))
  :enable (nfix fix)
  :expand (nthcdr (+ 1 k) x))

(define display-run ((cps unicode::code-point-listp))
  :returns (mv (run unicode::code-point-listp)
               (rest unicode::code-point-listp))
  :short "The code points of a list before its first newline character,
          and the rest of the list."
  :long
  (xdoc::topstring
   (xdoc::p
    "The function that is executed counts the code points of the run
     and then takes them, instead of building the run
     one code point at a time:
     a line of source code can be very long."))
  (mbe :logic (b* ((cps (unicode::code-point-list-fix cps))
                   ((when (or (endp cps)
                              (unicode::newline-character-p (car cps))))
                    (mv nil cps))
                   ((mv run rest) (display-run (cdr cps))))
                (mv (cons (car cps) run) rest))
       :exec (b* ((n (display-run-length cps 0)))
               (mv (take n cps) (nthcdr n cps))))
  :measure (len cps)
  :verify-guards nil

  ///

  (defret append-of-display-run
    (equal (append run rest)
           (unicode::code-point-list-fix cps))
    :hints (("Goal"
             :induct t
             :in-theory (enable display-run))))

  (defret display-newline-free-p-of-display-run
    (display-newline-free-p run)
    :hints (("Goal"
             :induct t
             :in-theory (enable display-run))))

  (defret consp-of-display-run
    (implies (and (consp cps)
                  (not (unicode::newline-character-p (car cps))))
             (consp run))
    :hints (("Goal"
             :in-theory (enable display-run)
             :expand (display-run cps))))

  (defret len-of-rest-of-display-run-bound
    (<= (len rest) (len cps))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable display-run))))

  (defret len-of-rest-of-display-run
    (implies (and (consp cps)
                  (not (unicode::newline-character-p (car cps))))
             (< (len rest) (len cps)))
    :rule-classes :linear
    :hints (("Goal"
             :in-theory (enable display-run)
             :expand (display-run cps))))

  (defruledl display-run-length-is-len-of-display-run
    (equal (display-run-length cps n)
           (+ (nfix n) (len (mv-nth 0 (display-run cps)))))
    :induct (display-run-length cps n)
    :enable (display-run-length display-run nfix fix))

  (defruledl take-of-len-of-display-run
    (implies (unicode::code-point-listp cps)
             (equal (take (len (mv-nth 0 (display-run cps))) cps)
                    (mv-nth 0 (display-run cps))))
    :induct (display-run cps)
    :enable (display-run take))

  (defruledl nthcdr-of-len-of-display-run
    (implies (unicode::code-point-listp cps)
             (equal (nthcdr (len (mv-nth 0 (display-run cps))) cps)
                    (mv-nth 1 (display-run cps))))
    :induct (display-run cps)
    :enable (display-run nthcdr))

  (verify-guards display-run
    :hints (("Goal"
             :in-theory (enable display-run-length-is-len-of-display-run
                                take-of-len-of-display-run
                                nthcdr-of-len-of-display-run
                                fix)
             :expand (display-run cps)))))

;;;;;;;;;;;;;;;;;;;;

(define display-piece-chunks ((cps unicode::code-point-listp)
                              (kind unicode::source-atom-kind-p)
                              (mark-allowed booleanp)
                              (start natp))
  :returns (chunks display-chunk-listp)
  :short "Chunks of a piece of a lexeme that starts at a given offset."
  :long
  (xdoc::topstring
   (xdoc::p
    "A piece is a part of a lexeme that is of one kind,
     such as a delimiter or the text of a comment.
     Each newline character of the piece is a chunk,
     and so is each run of other code points,
     as an atom of the given kind."))
  (b* ((cps (unicode::code-point-list-fix cps))
       (start (nfix start))
       ((when (endp cps)) nil)
       ((when (unicode::newline-character-p (car cps)))
        (cons (make-display-chunk-newline
               :code-point (car cps)
               :span (make-span :start start :end (1+ start)))
              (display-piece-chunks (cdr cps) kind mark-allowed (1+ start))))
       ((mv run rest) (display-run cps))
       (end (+ start (len run))))
    (cons (make-display-chunk-atom
           :atom (make-display-atom
                  :atom (unicode::make-conversion-atom
                         :atom (unicode::make-source-atom :code-points run
                                                          :kind kind)
                         :mark-allowed mark-allowed)
                  :span (make-span :start start :end end)))
          (display-piece-chunks rest kind mark-allowed end)))
  :measure (len cps)

  ///

  (defret display-chunk-list-code-points-of-display-piece-chunks
    (equal (display-chunk-list-code-points chunks)
           (unicode::code-point-list-fix cps))
    :hints (("Goal"
             :induct t
             :in-theory (enable display-piece-chunks
                                display-chunk-code-points
                                display-atom-code-points))))

  (defret display-chunk-list-wfp-of-display-piece-chunks
    (display-chunk-list-wfp chunks)
    :hints (("Goal"
             :induct t
             :in-theory (enable display-piece-chunks
                                display-chunk-wfp
                                display-atom-wfp
                                display-atom-code-points)))))

;;;;;;;;;;;;;;;;;;;;

(define display-cut ((cps unicode::code-point-listp) (n natp))
  :returns (mv (prefix unicode::code-point-listp
                       :hints (("Goal"
                                :induct t
                                :in-theory (enable display-cut nfix))))
               (rest unicode::code-point-listp
                     :hints (("Goal"
                              :induct t
                              :in-theory (enable display-cut nfix)))))
  :short "Cut a list of code points after its first @('n') code points,
          or at its end if it is shorter."
  (b* ((cps (unicode::code-point-list-fix cps))
       (n (nfix n))
       ((when (or (zp n) (endp cps))) (mv nil cps))
       ((mv prefix rest) (display-cut (cdr cps) (1- n))))
    (mv (cons (car cps) prefix) rest))
  :measure (len cps)
  :verify-guards :after-returns

  ///

  (defret append-of-display-cut
    (equal (append prefix rest)
           (unicode::code-point-list-fix cps))
    :hints (("Goal"
             :induct t
             :in-theory (enable display-cut nfix))))

  (defret append-of-display-cut-and-more
    (equal (append prefix (append rest more))
           (append (unicode::code-point-list-fix cps) more))
    :hints (("Goal"
             :induct t
             :in-theory (enable display-cut nfix)
             :expand (append (unicode::code-point-list-fix cps) more)))))

;;;;;;;;;;;;;;;;;;;;

(define display-delimited-chunks ((cps unicode::code-point-listp)
                                  (open natp)
                                  (close natp)
                                  (suffix natp)
                                  (kind unicode::source-atom-kind-p)
                                  (mark-allowed booleanp)
                                  (content-mark booleanp)
                                  (start natp))
  :returns (chunks display-chunk-listp)
  :short "Chunks of a lexeme that has an opening delimiter,
          a content, a closing delimiter and a suffix,
          each of which may be empty."
  :long
  (xdoc::topstring
   (xdoc::p
    "The delimiters and the suffix are given by their numbers
     of code points; the content, of the given kind, is the rest.
     If the lexeme is shorter than those numbers together,
     the opening delimiter is taken first, then the suffix,
     then the closing delimiter.
     The first flag says if a mark can be put before the lexeme,
     and the second if one can be put before the content."))
  (b* ((start (nfix start))
       ((mv opening rest) (display-cut cps open))
       ((mv body ending)
        (display-cut rest (nfix (- (len rest) (nfix suffix)))))
       ((mv content closing)
        (display-cut body (nfix (- (len body) (nfix close)))))
       (other (unicode::source-atom-kind-other))
       (start1 (+ start (len opening)))
       (start2 (+ start1 (len content)))
       (start3 (+ start2 (len closing))))
    (append (display-piece-chunks opening other mark-allowed start)
            (display-piece-chunks content kind content-mark start1)
            (display-piece-chunks closing other nil start2)
            (display-piece-chunks ending other nil start3)))

  ///

  (defret display-chunk-list-code-points-of-display-delimited-chunks
    (equal (display-chunk-list-code-points chunks)
           (unicode::code-point-list-fix cps))
    :hints (("Goal" :in-theory (enable display-delimited-chunks))))

  (defret display-chunk-list-wfp-of-display-delimited-chunks
    (display-chunk-list-wfp chunks)
    :hints (("Goal" :in-theory (enable display-delimited-chunks)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The chunks of a lexeme and of a list of lexemes.

(define display-string-length ((string stringp))
  :returns (n natp)
  :short "Number of code points of a string of the lexer,
          which holds UTF-8."
  (b* ((nats (utf-8-string-to-code-points string)))
    (if (reserrp nats)
        0
      (len nats))))

;;;;;;;;;;;;;;;;;;;;

(define display-number-shape ((suffix stringp))
  :returns (mv (open natp)
               (close natp)
               (suffix-length natp)
               (kind unicode::source-atom-kind-p)
               (first booleanp))
  :short "How a number is cut: see @(tsee lexeme-display-shape)."
  :long
  (xdoc::topstring
   (xdoc::p
    "A suffix is ASCII when it has as many code points as bytes.
     It is then part of the numeric atom."))
  (b* ((n (display-string-length suffix)))
    (mv 0
        0
        (if (equal n (length (acl2::str-fix suffix))) 0 n)
        (unicode::source-atom-kind-numeric)
        t)))

;;;;;;;;;;;;;;;;;;;;

(define lexeme-display-shape ((lexeme lexemep))
  :returns (mv (open natp)
               (close natp)
               (suffix natp)
               (kind unicode::source-atom-kind-p)
               (first booleanp))
  :short "How a lexeme is cut into an opening delimiter, a content,
          a closing delimiter and a suffix."
  :long
  (xdoc::topstring
   (xdoc::p
    "The results are the numbers of code points of the opening delimiter,
     of the closing delimiter and of the suffix,
     the kind of the atoms of the content,
     and whether the content is the first atom of the lexeme,
     which is the case when the lexeme has no opening delimiter.
     See @(see display-lines) for the table."))
  (lexeme-case
   lexeme
   :whitespace (mv 0 0 0 (unicode::source-atom-kind-whitespace) t)
   :comment (mv 2
                (if lexeme.block 2 0)
                0
                (unicode::source-atom-kind-comment-content)
                nil)
   :shebang (mv 2 0 0 (unicode::source-atom-kind-comment-content) nil)
   :token
   (token-case
    lexeme.token
    :doc-comment (mv 3
                     (if lexeme.token.block 2 0)
                     0
                     (unicode::source-atom-kind-comment-content)
                     nil)
    :lit
    (lit-case
     lexeme.token.lit
     :int (display-number-shape (int-lit->suffix lexeme.token.lit.int))
     :float (display-number-shape
             (float-lit->suffix lexeme.token.lit.float))
     :char (mv (if (char-lit->byte lexeme.token.lit.char) 2 1)
               1
               (display-string-length
                (char-lit->suffix lexeme.token.lit.char))
               (unicode::source-atom-kind-other)
               nil)
     :str (b* (((str-lit str) lexeme.token.lit.str)
               (hashes (if str.raw (nfix str.raw) 0)))
            (mv (+ (str-kind-case str.kind :plain 0 :byte 1 :c 1)
                   (if str.raw (+ 1 hashes) 0)
                   1)
                (+ 1 hashes)
                (display-string-length str.suffix)
                (unicode::source-atom-kind-other)
                nil)))
    :otherwise (mv 0 0 0 (unicode::source-atom-kind-other) t))))

;;;;;;;;;;;;;;;;;;;;

(define lexeme-plain-integer-p ((lexeme lexemep))
  :returns (yes/no booleanp)
  :short "Check if a lexeme is an integer literal without a suffix."
  (lexeme-case
   lexeme
   :token (token-case
           lexeme.token
           :lit (lit-case
                 lexeme.token.lit
                 :int (equal (int-lit->suffix lexeme.token.lit.int) "")
                 :otherwise nil)
           :otherwise nil)
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;

(define lexeme-dot-p ((lexeme lexemep))
  :returns (yes/no booleanp)
  :short "Check if a lexeme is the punctuation of one dot."
  (lexeme-case
   lexeme
   :token (token-case
           lexeme.token
           :punct (equal lexeme.token.value ".")
           :otherwise nil)
   :otherwise nil))

;;;;;;;;;;;;;;;;;;;;

(define lexeme-display-chunks ((lexeme lexemep)
                               (start natp)
                               (mark-allowed booleanp))
  :returns (chunks display-chunk-listp)
  :short "Chunks of a lexeme that starts at a given offset."
  :long
  (xdoc::topstring
   (xdoc::p
    "The flag says if a mark can be put before the lexeme.
     None can be put before a shebang.
     The code points of a lexeme of a well-formed source unit
     are code points of Unicode; if they were not,
     the lexeme would have no chunks."))
  (b* (((mv open close suffix kind first) (lexeme-display-shape lexeme))
       (cps (lexeme-code-points lexeme))
       (cps (and (unicode::code-point-listp cps) cps))
       (mark (and mark-allowed
                  (not (lexeme-case lexeme :shebang))
                  t)))
    (display-delimited-chunks
     cps open close suffix kind mark (and first mark) start))

  ///

  (defret display-chunk-list-code-points-of-lexeme-display-chunks
    (implies (unicode::code-point-listp (lexeme-code-points lexeme))
             (equal (display-chunk-list-code-points chunks)
                    (lexeme-code-points lexeme)))
    :hints (("Goal" :in-theory (enable lexeme-display-chunks))))

  (defret display-chunk-list-wfp-of-lexeme-display-chunks
    (display-chunk-list-wfp chunks)
    :hints (("Goal" :in-theory (enable lexeme-display-chunks)))))

;;;;;;;;;;;;;;;;;;;;

(define lexeme+span-list-display-chunks ((lexemes lexeme+span-listp)
                                         (after-integer booleanp)
                                         (after-dot booleanp))
  :returns (chunks display-chunk-listp)
  :short "Chunks of a list of lexemes, one lexeme after the other."
  :long
  (xdoc::topstring
   (xdoc::p
    "The first flag says if the lexeme before the list
     is an integer literal without a suffix,
     and the second if it is a dot that directly follows one:
     then no mark can be put before the first lexeme of the list."))
  (b* ((lexemes (lexeme+span-list-fix lexemes))
       ((when (endp lexemes)) nil)
       ((lexeme+span first) (car lexemes))
       (integer (lexeme-plain-integer-p first.lexeme))
       (dot (and after-integer
                 (lexeme-dot-p first.lexeme))))
    (append (lexeme-display-chunks first.lexeme
                                   (span->start first.span)
                                   (not after-dot))
            (lexeme+span-list-display-chunks (cdr lexemes) integer dot)))
  :measure (len lexemes)

  ///

  (defret display-chunk-list-code-points-of-lexeme+span-list-display-chunks
    (implies (unicode::code-point-listp
              (lexeme+span-list-code-points lexemes))
             (equal (display-chunk-list-code-points chunks)
                    (lexeme+span-list-code-points lexemes)))
    :hints (("Goal"
             :induct t
             :in-theory (enable lexeme+span-list-display-chunks
                                lexeme+span-list-code-points))))

  (defret display-chunk-list-wfp-of-lexeme+span-list-display-chunks
    (display-chunk-list-wfp chunks)
    :hints (("Goal"
             :induct t
             :in-theory (enable lexeme+span-list-display-chunks)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; From chunks to lines.

(define display-chunks-line-atoms ((chunks display-chunk-listp))
  :returns (atoms display-atom-listp)
  :short "Atoms of the first line of a list of chunks:
          the chunks before the first newline character."
  (b* ((chunks (display-chunk-list-fix chunks))
       ((when (endp chunks)) nil)
       (chunk (car chunks)))
    (display-chunk-case
     chunk
     :newline nil
     :atom (cons chunk.atom
                 (display-chunks-line-atoms (cdr chunks)))))
  :measure (len chunks))

;;;;;;;;;;;;;;;;;;;;

(define display-chunks-line-rest ((chunks display-chunk-listp))
  :returns (rest display-chunk-listp)
  :short "Chunks from the first newline character on."
  (b* ((chunks (display-chunk-list-fix chunks))
       ((when (endp chunks)) nil)
       ((when (display-chunk-case (car chunks) :newline)) chunks))
    (display-chunks-line-rest (cdr chunks)))
  :measure (len chunks)

  ///

  (defret len-of-display-chunks-line-rest
    (<= (len rest) (len chunks))
    :rule-classes :linear
    :hints (("Goal"
             :induct t
             :in-theory (enable display-chunks-line-rest))))

  (defret display-chunk-kind-of-car-of-display-chunks-line-rest
    (implies (consp rest)
             (equal (display-chunk-kind (car rest)) :newline))
    :hints (("Goal"
             :induct t
             :in-theory (enable display-chunks-line-rest)))))

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-list-end ((chunks display-chunk-listp) (end natp))
  :returns (new-end natp)
  :short "Offset at which the last chunk of a list ends,
          or the given offset if the list is empty."
  (b* ((chunks (display-chunk-list-fix chunks))
       ((when (endp chunks)) (nfix end)))
    (display-chunk-list-end (cdr chunks)
                            (span->end (display-chunk-span (car chunks)))))
  :measure (len chunks))

;;;;;;;;;;;;;;;;;;;;

(define display-chunks-to-lines ((chunks display-chunk-listp))
  :returns (lines display-line-listp)
  :short "Lines of a list of chunks."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each newline character ends a line,
     whose atoms are the chunks before it.
     Chunks after the last newline character
     are a line without a terminator."))
  (b* ((chunks (display-chunk-list-fix chunks))
       ((when (endp chunks)) nil)
       (atoms (display-chunks-line-atoms chunks))
       (rest (display-chunks-line-rest chunks))
       (start (span->start (display-chunk-span (car chunks))))
       ((when (endp rest))
        (list (make-display-line
               :atoms atoms
               :terminator nil
               :span (make-span
                      :start start
                      :end (display-chunk-list-end chunks start)))))
       (newline (car rest)))
    (cons (make-display-line
           :atoms atoms
           :terminator (display-chunk-newline->code-point newline)
           :span (make-span
                  :start start
                  :end (span->end (display-chunk-span newline))))
          (display-chunks-to-lines (cdr rest))))
  :measure (len chunks)
  :verify-guards :after-returns)

;;;;;;;;;;;;;;;;;;;;

(defrulel display-chunk-code-points-when-newline
  (implies (equal (display-chunk-kind chunk) :newline)
           (equal (display-chunk-code-points chunk)
                  (list (display-chunk-newline->code-point chunk))))
  :enable display-chunk-code-points)

(defrulel display-atom-list-code-points-of-line-atoms-when-no-rest
  (implies (not (consp (display-chunks-line-rest chunks)))
           (equal (display-atom-list-code-points
                   (display-chunks-line-atoms chunks))
                  (display-chunk-list-code-points
                   (display-chunk-list-fix chunks))))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           display-chunk-list-code-points-when-consp))

(defrulel display-atom-list-code-points-of-line-atoms-and-rest
  (implies (consp (display-chunks-line-rest chunks))
           (equal (append (display-atom-list-code-points
                           (display-chunks-line-atoms chunks))
                          (cons (display-chunk-newline->code-point
                                 (car (display-chunks-line-rest chunks)))
                                (display-chunk-list-code-points
                                 (cdr (display-chunks-line-rest chunks)))))
                  (display-chunk-list-code-points
                   (display-chunk-list-fix chunks))))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           display-chunk-list-code-points-when-consp))

(defrulel display-atom-list-texts-of-line-atoms-when-no-rest
  (implies (not (consp (display-chunks-line-rest chunks)))
           (equal (display-atom-list-texts
                   (display-chunks-line-atoms chunks))
                  (display-chunk-list-texts
                   (display-chunk-list-fix chunks))))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           display-chunk-list-texts-when-consp))

(defrulel display-atom-list-texts-of-line-atoms-and-rest
  (implies (consp (display-chunks-line-rest chunks))
           (equal (append (display-atom-list-texts
                           (display-chunks-line-atoms chunks))
                          (cons (list (display-chunk-newline->code-point
                                       (car (display-chunks-line-rest
                                             chunks))))
                                (display-chunk-list-texts
                                 (cdr (display-chunks-line-rest chunks)))))
                  (display-chunk-list-texts
                   (display-chunk-list-fix chunks))))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           display-chunk-list-texts-when-consp))

(defrulel display-atom-list-wfp-of-display-chunks-line-atoms
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-wfp chunks))
           (display-atom-list-wfp (display-chunks-line-atoms chunks)))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms display-chunk-wfp))

(defrulel display-chunk-list-wfp-of-display-chunks-line-rest
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-wfp chunks))
           (display-chunk-list-wfp (display-chunks-line-rest chunks)))
  :induct (display-chunks-line-rest chunks)
  :enable display-chunks-line-rest)

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-list-code-points-of-display-chunks-to-lines
  :short "The lines of a list of chunks have its code points."
  (equal (display-line-list-code-points (display-chunks-to-lines chunks))
         (display-chunk-list-code-points (display-chunk-list-fix chunks)))
  :induct (display-chunks-to-lines chunks)
  :enable (display-chunks-to-lines
           display-line-code-points))

(defrule display-line-list-texts-of-display-chunks-to-lines
  :short "The lines of a list of chunks have its chunks, as they are:
          the atoms and the terminators of the lines, in order,
          have the code points of each chunk."
  (equal (display-line-list-texts (display-chunks-to-lines chunks))
         (display-chunk-list-texts (display-chunk-list-fix chunks)))
  :induct (display-chunks-to-lines chunks)
  :enable (display-chunks-to-lines
           display-line-texts))

(defrule display-line-list-wfp-of-display-chunks-to-lines
  :short "The atoms of the lines of a list of chunks are not empty
          and have no newline character,
          if that is the case of the atoms among the chunks."
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-wfp chunks))
           (display-line-list-wfp (display-chunks-to-lines chunks)))
  :induct (display-chunks-to-lines chunks)
  :enable (display-chunks-to-lines
           display-line-wfp))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The lines of a source unit.

(define source-unit-display-lines ((unit source-unitp))
  :returns (lines display-line-listp)
  :short "Lines of a source unit, each with its atoms."
  :long
  (xdoc::topstring
   (xdoc::p
    "See @(see display-lines)."))
  (display-chunks-to-lines
   (lexeme+span-list-display-chunks (source-unit->lexemes unit) nil nil))

  ///

  (defrule display-line-list-code-points-of-source-unit-display-lines
    :short "The lines of a well-formed source unit give back its text."
    (implies (source-unit-wfp unit)
             (equal (display-line-list-code-points
                     (source-unit-display-lines unit))
                    (source-unit-text unit)))
    :enable (source-unit-display-lines
             source-unit-wfp
             source-unit-text))

  (defrule display-line-list-wfp-of-source-unit-display-lines
    :short "No atom of the lines of a source unit is empty,
            and none has a newline character."
    (display-line-list-wfp (source-unit-display-lines unit))
    :enable source-unit-display-lines))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The spans of the atoms and of the lines.

(define display-atom-located-p ((atom display-atomp) (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if an atom is in a text where its span says."
  (equal (span-text (display-atom->span atom) text)
         (display-atom-code-points atom)))

;;;;;;;;;;;;;;;;;;;;

(define display-atom-list-located-p ((atoms display-atom-listp)
                                     (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if each atom of a list
          is in a text where its span says."
  (b* ((atoms (display-atom-list-fix atoms))
       ((when (endp atoms)) t))
    (and (display-atom-located-p (car atoms) text)
         (display-atom-list-located-p (cdr atoms) text)))
  :measure (len atoms))

;;;;;;;;;;;;;;;;;;;;

(define display-line-located-p ((line display-linep) (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if a line, with its terminator, and each of its atoms
          are in a text where their spans say."
  (b* (((display-line line)))
    (and (equal (span-text line.span text)
                (display-line-code-points line))
         (display-atom-list-located-p line.atoms text))))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-located-p ((lines display-line-listp)
                                     (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if each line of a list, with its terminator,
          and each atom of each line
          are in a text where their spans say."
  (b* ((lines (display-line-list-fix lines))
       ((when (endp lines)) t))
    (and (display-line-located-p (car lines) text)
         (display-line-list-located-p (cdr lines) text)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define display-line-list-tiles-p ((lines display-line-listp)
                                   (start natp)
                                   (end natp))
  :returns (yes/no booleanp)
  :short "Check if the spans of the lines of a list
          tile a text from one offset to another."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of the first line starts at the first offset,
     each span is as long as its line with its terminator
     (see @(tsee display-line-code-points)),
     each line starts where the line before it ends,
     and the last line ends at the second offset."))
  (b* ((lines (display-line-list-fix lines))
       (start (nfix start))
       ((when (endp lines)) (equal start (nfix end)))
       ((display-line line) (car lines))
       (line-end (+ start (len (display-line-code-points line)))))
    (and (equal (span->start line.span) start)
         (equal (span->end line.span) line-end)
         (display-line-list-tiles-p (cdr lines) line-end end)))
  :measure (len lines))

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-list-located-p ((chunks display-chunk-listp)
                                      (text nat-listp))
  :returns (yes/no booleanp)
  :short "Check if each chunk of a list
          is in a text where its span says."
  (b* ((chunks (display-chunk-list-fix chunks))
       ((when (endp chunks)) t))
    (and (equal (span-text (display-chunk-span (car chunks)) text)
                (display-chunk-code-points (car chunks)))
         (display-chunk-list-located-p (cdr chunks) text)))
  :measure (len chunks))

;;;;;;;;;;;;;;;;;;;;

(define display-chunk-list-contiguous-p ((chunks display-chunk-listp)
                                         (start natp))
  :returns (yes/no booleanp)
  :short "Check if the spans of the chunks of a list
          follow one another from an offset."
  :long
  (xdoc::topstring
   (xdoc::p
    "The span of the first chunk starts at the offset,
     each span is as long as the code points of its chunk,
     which is not empty,
     and each chunk starts where the chunk before it ends."))
  (b* ((chunks (display-chunk-list-fix chunks))
       (start (nfix start))
       ((when (endp chunks)) t)
       (span (display-chunk-span (car chunks)))
       (end (+ start (len (display-chunk-code-points (car chunks))))))
    (and (equal (span->start span) start)
         (equal (span->end span) end)
         (< start end)
         (display-chunk-list-contiguous-p (cdr chunks) end)))
  :measure (len chunks))

;;;;;;;;;;;;;;;;;;;;

; The chunks of the lexemes follow one another.

(defrulel display-chunk-list-contiguous-p-of-nil
  (display-chunk-list-contiguous-p nil start)
  :enable display-chunk-list-contiguous-p)

(defrulel display-chunk-list-contiguous-p-of-display-piece-chunks
  (display-chunk-list-contiguous-p
   (display-piece-chunks cps kind mark-allowed start)
   start)
  :induct (display-piece-chunks cps kind mark-allowed start)
  :enable (display-piece-chunks
           display-chunk-list-contiguous-p
           display-chunk-span
           display-chunk-code-points
           display-atom-code-points))

(defrulel display-chunk-list-contiguous-p-of-append
  (implies (and (display-chunk-listp a)
                (display-chunk-listp b))
           (equal (display-chunk-list-contiguous-p (append a b) start)
                  (and (display-chunk-list-contiguous-p a start)
                       (display-chunk-list-contiguous-p
                        b
                        (+ (nfix start)
                           (len (display-chunk-list-code-points a)))))))
  :induct (display-chunk-list-contiguous-p a start)
  :enable (display-chunk-list-contiguous-p
           display-chunk-list-code-points-when-consp
           fix)
  :expand (display-chunk-list-contiguous-p (append a b) start))

(defrulel display-chunk-list-contiguous-p-of-display-delimited-chunks
  (display-chunk-list-contiguous-p
   (display-delimited-chunks
    cps open close suffix kind mark-allowed content-mark start)
   start)
  :enable display-delimited-chunks)

(defrulel display-chunk-list-contiguous-p-of-lexeme-display-chunks
  (implies (and (natp offset)
                (equal start offset))
           (display-chunk-list-contiguous-p
            (lexeme-display-chunks lexeme start mark-allowed)
            offset))
  :enable lexeme-display-chunks)

(local
 (defun display-prefix-induct (x y)
   (if (or (atom x) (atom y))
       (list x y)
     (display-prefix-induct (cdr x) (cdr y)))))

(defrulel code-point-listp-when-prefixp
  (implies (and (prefixp x y)
                (unicode::code-point-listp y)
                (true-listp x))
           (unicode::code-point-listp x))
  :induct (display-prefix-induct x y)
  :enable prefixp)

(defruledl span->end-as-start-and-length
  (implies (< (span->start span) (span->end span))
           (equal (span->end span)
                  (+ (span->start span) (span-length span))))
  :enable (span-length nfix))

(local
 (defun display-tiles-induct (lexemes text offset after-integer after-dot)
   (declare (xargs :measure (len lexemes)))
   (if (atom lexemes)
       (list text offset after-integer after-dot)
     (display-tiles-induct
      (cdr lexemes)
      (nthcdr (span-length (lexeme+span->span (car lexemes))) text)
      (span->end (lexeme+span->span (car lexemes)))
      (lexeme-plain-integer-p (lexeme+span->lexeme (car lexemes)))
      (and after-integer
           (lexeme-dot-p (lexeme+span->lexeme (car lexemes))))))))

(defrulel display-chunk-list-contiguous-p-of-lexeme+span-list-display-chunks
  (implies (and (lexeme+span-list-tiles-p lexemes text offset)
                (lexeme+span-listp lexemes)
                (nat-listp text)
                (unicode::code-point-listp text)
                (natp offset))
           (display-chunk-list-contiguous-p
            (lexeme+span-list-display-chunks lexemes after-integer after-dot)
            offset))
  :induct (display-tiles-induct lexemes text offset after-integer after-dot)
  :enable (lexeme+span-list-tiles-p
           lexeme+span-list-display-chunks
           span->end-as-start-and-length
           fix))

;;;;;;;;;;;;;;;;;;;;

; Chunks that follow one another from the start of a text
; and have its code points are where their spans say.

(local
 (defun display-located-induct (chunks before)
   (declare (xargs :measure (len chunks)))
   (if (atom chunks)
       before
     (display-located-induct
      (cdr chunks)
      (append before (display-chunk-code-points (car chunks)))))))

(local
 (defun display-cdr-induct (x)
   (if (atom x)
       x
     (display-cdr-induct (cdr x)))))

(defrulel nat-listp-when-code-point-listp
  (implies (unicode::code-point-listp x)
           (nat-listp x))
  :induct (display-cdr-induct x)
  :enable (unicode::code-point-listp unicode::code-point-p nat-listp))

(defruledl display-chunk-list-located-p-when-contiguous-lemma
  (implies (and (display-chunk-listp chunks)
                (nat-listp before)
                (display-chunk-list-contiguous-p chunks (len before))
                (equal text
                       (append before
                               (display-chunk-list-code-points chunks))))
           (display-chunk-list-located-p chunks text))
  :induct (display-located-induct chunks before)
  :enable (display-chunk-list-located-p
           display-chunk-list-contiguous-p
           display-chunk-list-code-points-when-consp
           span-text
           span-length
           nfix))

(defrulel display-chunk-list-located-p-when-contiguous
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-contiguous-p chunks 0)
                (equal (display-chunk-list-code-points chunks) text))
           (display-chunk-list-located-p chunks text))
  :enable display-chunk-list-located-p-when-contiguous-lemma
  :restrict ((display-chunk-list-located-p-when-contiguous-lemma
              ((before nil)))))

;;;;;;;;;;;;;;;;;;;;

; The atoms of the lines are where their spans say.

(local
 (define display-line-list-atoms-located-p ((lines display-line-listp)
                                            (text nat-listp))
   :returns (yes/no booleanp)
   (b* ((lines (display-line-list-fix lines))
        ((when (endp lines)) t))
     (and (display-atom-list-located-p (display-line->atoms (car lines))
                                       text)
          (display-line-list-atoms-located-p (cdr lines) text)))
   :measure (len lines)))

(defrulel display-atom-list-located-p-of-display-chunks-line-atoms
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-located-p chunks text))
           (display-atom-list-located-p (display-chunks-line-atoms chunks)
                                        text))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunk-list-located-p
           display-atom-list-located-p
           display-atom-located-p
           display-chunk-span
           display-chunk-code-points))

(defrulel display-chunk-list-located-p-of-display-chunks-line-rest
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-located-p chunks text))
           (display-chunk-list-located-p (display-chunks-line-rest chunks)
                                         text))
  :induct (display-chunks-line-rest chunks)
  :enable (display-chunks-line-rest
           display-chunk-list-located-p))

(defrulel display-chunk-list-located-p-of-cdr
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-located-p chunks text))
           (display-chunk-list-located-p (cdr chunks) text))
  :enable display-chunk-list-located-p)

(defrulel display-line-list-atoms-located-p-of-display-chunks-to-lines
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-located-p chunks text))
           (display-line-list-atoms-located-p (display-chunks-to-lines chunks)
                                              text))
  :induct (display-chunks-to-lines chunks)
  :enable (display-chunks-to-lines
           display-line-list-atoms-located-p))

;;;;;;;;;;;;;;;;;;;;

; The spans of the lines tile the text.

(defrulel display-chunk-list-contiguous-p-after-first-line
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-contiguous-p chunks start)
                (consp (display-chunks-line-rest chunks)))
           (and (display-chunk-list-contiguous-p
                 (cdr (display-chunks-line-rest chunks))
                 (+ 1
                    (nfix start)
                    (len (display-atom-list-code-points
                          (display-chunks-line-atoms chunks)))))
                (equal (span->end
                        (display-chunk-span
                         (car (display-chunks-line-rest chunks))))
                       (+ 1
                          (nfix start)
                          (len (display-atom-list-code-points
                                (display-chunks-line-atoms chunks)))))))
  :induct (display-chunk-list-contiguous-p chunks start)
  :enable (display-chunk-list-contiguous-p
           display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           fix))

(defrulel display-chunk-list-end-when-contiguous
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-contiguous-p chunks start))
           (equal (display-chunk-list-end chunks start)
                  (+ (nfix start)
                     (len (display-chunk-list-code-points chunks)))))
  :induct (display-chunk-list-contiguous-p chunks start)
  :enable (display-chunk-list-contiguous-p
           display-chunk-list-end
           display-chunk-list-code-points-when-consp
           fix))

(defruledl len-of-display-chunk-list-code-points-when-rest
  (implies (and (display-chunk-listp chunks)
                (consp (display-chunks-line-rest chunks)))
           (equal (len (display-chunk-list-code-points chunks))
                  (+ 1
                     (len (display-atom-list-code-points
                           (display-chunks-line-atoms chunks)))
                     (len (display-chunk-list-code-points
                           (cdr (display-chunks-line-rest chunks)))))))
  :induct (display-chunks-line-atoms chunks)
  :enable (display-chunks-line-atoms
           display-chunks-line-rest
           display-chunk-code-points
           display-chunk-list-code-points-when-consp
           fix))

(local
 (defun display-lines-induct (chunks start)
   (declare (xargs :measure (len chunks)
                   :hints (("Goal"
                            :in-theory
                            (enable len-of-display-chunks-line-rest)))))
   (b* (((when (atom chunks)) start)
        (rest (display-chunks-line-rest chunks))
        ((when (atom rest)) start))
     (display-lines-induct
      (cdr rest)
      (+ 1
         (nfix start)
         (len (display-atom-list-code-points
               (display-chunks-line-atoms chunks))))))))

(defrulel display-line-list-tiles-p-of-display-chunks-to-lines
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-contiguous-p chunks start)
                (equal (nfix end)
                       (+ (nfix start)
                          (len (display-chunk-list-code-points chunks)))))
           (display-line-list-tiles-p (display-chunks-to-lines chunks)
                                      start
                                      end))
  :induct (display-lines-induct chunks start)
  :enable (display-chunks-to-lines
           display-line-list-tiles-p
           display-line-code-points
           display-chunk-list-contiguous-p
           len-of-display-chunk-list-code-points-when-rest
           fix))

;;;;;;;;;;;;;;;;;;;;

; Lines that tile a text and have its code points
; are where their spans say.

(local
 (define display-line-list-spans-located-p ((lines display-line-listp)
                                            (text nat-listp))
   :returns (yes/no booleanp)
   (b* ((lines (display-line-list-fix lines))
        ((when (endp lines)) t))
     (and (equal (span-text (display-line->span (car lines)) text)
                 (display-line-code-points (car lines)))
          (display-line-list-spans-located-p (cdr lines) text)))
   :measure (len lines)))

(defruledl display-line-list-code-points-when-consp
  (implies (consp x)
           (equal (display-line-list-code-points x)
                  (append (display-line-code-points (car x))
                          (display-line-list-code-points (cdr x)))))
  :enable display-line-list-code-points)

(local
 (defun display-line-located-induct (lines before)
   (declare (xargs :measure (len lines)))
   (if (atom lines)
       before
     (display-line-located-induct
      (cdr lines)
      (append before (display-line-code-points (car lines)))))))

(defruledl display-line-list-spans-located-p-when-tiles-lemma
  (implies (and (display-line-listp lines)
                (nat-listp before)
                (display-line-list-tiles-p lines (len before) end)
                (equal text
                       (append before
                               (display-line-list-code-points lines))))
           (display-line-list-spans-located-p lines text))
  :induct (display-line-located-induct lines before)
  :enable (display-line-list-spans-located-p
           display-line-list-tiles-p
           display-line-list-code-points-when-consp
           span-text
           span-length
           nfix
           fix))

(defrulel display-line-list-spans-located-p-of-display-chunks-to-lines
  (implies (and (display-chunk-listp chunks)
                (display-chunk-list-contiguous-p chunks 0)
                (equal (display-chunk-list-code-points chunks) text))
           (display-line-list-spans-located-p (display-chunks-to-lines chunks)
                                              text))
  :enable (display-line-list-spans-located-p-when-tiles-lemma
           nfix
           fix)
  :restrict ((display-line-list-spans-located-p-when-tiles-lemma
              ((before nil)
               (end (len (display-chunk-list-code-points chunks)))))))

(defrulel display-line-list-located-p-when-atoms-and-spans
  (implies (and (display-line-listp lines)
                (display-line-list-atoms-located-p lines text)
                (display-line-list-spans-located-p lines text))
           (display-line-list-located-p lines text))
  :induct (display-cdr-induct lines)
  :enable (display-line-list-located-p
           display-line-located-p
           display-line-list-atoms-located-p
           display-line-list-spans-located-p))

;;;;;;;;;;;;;;;;;;;;

(defrule display-line-list-located-p-of-source-unit-display-lines
  :short "Each line of a well-formed source unit, with its terminator,
          and each atom of each line
          are in the text of the unit where their spans say."
  (implies (source-unit-wfp unit)
           (display-line-list-located-p (source-unit-display-lines unit)
                                        (source-unit-text unit)))
  :enable (source-unit-display-lines
           source-unit-wfp
           source-unit-text))

(defrule display-line-list-tiles-p-of-source-unit-display-lines
  :short "The spans of the lines of a well-formed source unit
          tile its text: the first line starts at offset 0,
          each line starts where the line before it ends,
          and the last line ends at the end of the text."
  (implies (source-unit-wfp unit)
           (display-line-list-tiles-p (source-unit-display-lines unit)
                                      0
                                      (len (source-unit-text unit))))
  :enable (source-unit-display-lines
           source-unit-wfp
           source-unit-text
           fix))
