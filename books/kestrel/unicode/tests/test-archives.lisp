; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)


; The files of the conformance tests in the archives of ../data/tests/, and
; functions that split their lines.
;
; Each archive ../data/tests/<test>.tar.xz is a tar file compressed with xz
; that has the file of a conformance test of each supported version, under
; <version>/, as Unicode publishes it.  A test gets the files that it needs
; from test-archive-files, which extracts them with tar into a new directory
; that mktemp makes, reads them, and removes the directory, so that nothing
; is written in the directory of the library.
;
; Running mktemp, tar and rm needs a trust tag, which the file cert.acl2 of
; this directory allows.  Certifying a book that reads an archive needs a tar
; that reads files compressed with xz, such as the tar of macOS, or GNU tar
; with the program xz.
;
; The files are not read from the standard output of tar, because in GCL
; sys-call+ reads the output of a command line by line, concatenating each
; line to the text before it, in time quadratic in the length of the text;
; these files have up to 8 MB.  Read-file-into-string reads a file in time
; linear in its length, as one character for each byte, in every host Lisp.


(in-package "UNICODE")

(include-book "../code-points")

(include-book "std/strings/decimal" :dir :system)
(include-book "std/strings/hex" :dir :system)
(include-book "std/strings/strpos" :dir :system)
(include-book "std/strings/strprefixp" :dir :system)
(include-book "std/strings/strrpos" :dir :system)
(include-book "std/strings/strtok" :dir :system)

(local (include-book "std/typed-lists/string-listp" :dir :system))
(local (include-book "std/typed-lists/character-listp" :dir :system))

(acl2::controlled-configuration)

(defttag :unicode-test-archives)


; The characters of a line before its comment, which starts with #.

(define test-file-uncomment ((chars character-listp))
  :returns (before character-listp :hyp (character-listp chars))
  (cond ((endp chars) nil)
        ((eql (car chars) #\#) nil)
        (t (cons (car chars) (test-file-uncomment (cdr chars)))))
  :hooks nil)

; The words of a string, separated by spaces and tabs.

(define test-file-words ((string stringp))
  :returns (words string-listp)
  (str::strtok string (list #\Space #\Tab #\Return))
  :hooks nil)

; The lines of LINES that have a word before their comment, each without
; its comment, after the lines of ACC, which are in reverse order.

(define test-file-data-lines-from ((lines string-listp) (acc string-listp))
  :returns (data-lines string-listp :hyp (string-listp acc))
  (b* (((when (endp lines)) (rev acc))
       (data (str::implode
              (test-file-uncomment (str::explode (car lines))))))
    (test-file-data-lines-from (cdr lines)
                               (if (consp (test-file-words data))
                                   (cons data acc)
                                 acc)))
  :hooks nil)

; The lines of a text that have a word before their comment, which starts
; with #, each without its comment, in order.  In the files of the
; conformance tests, # occurs only at the start of a comment.

(define test-file-data-lines ((text stringp))
  :returns (lines string-listp)
  (test-file-data-lines-from (str::strtok text (list #\Newline)) nil)
  :hooks nil)

; The fields of a line, separated by semicolons, empty ones included, when
; CHARS is the rest of the line, FIELDS the fields before, in reverse order,
; and FIELD the characters of the current field so far, in reverse order.

(define test-file-fields-from ((chars character-listp)
                               (field character-listp)
                               (fields string-listp))
  :returns (all-fields string-listp
                       :hyp (and (character-listp chars)
                                 (character-listp field)
                                 (string-listp fields)))
  (cond ((endp chars) (rev (cons (str::implode (rev field)) fields)))
        ((eql (car chars) #\;)
         (test-file-fields-from (cdr chars)
                                nil
                                (cons (str::implode (rev field)) fields)))
        (t (test-file-fields-from (cdr chars) (cons (car chars) field) fields)))
  :hooks nil)

; The fields of a line, separated by semicolons, empty ones included.

(define test-file-fields ((line stringp))
  :returns (fields string-listp)
  (test-file-fields-from (str::explode line) nil nil)
  :hooks nil)

; The code points that words of four to six hex digits stand for; the first
; result is t if a word is not one.

(define test-file-code-points ((words string-listp))
  :returns (mv (erp booleanp)
               (cps code-point-listp
                    :hints (("Goal" :induct t
                             :in-theory (enable code-point-p)))))
  (b* (((when (endp words)) (mv nil nil))
       (word (car words))
       (value (str::strval16 word))
       ((unless (and value
                     (<= 4 (length word))
                     (<= (length word) 6)
                     (<= value #x10FFFF)))
        (mv t nil))
       ((mv erp cps) (test-file-code-points (cdr words))))
    (mv erp (cons value cps)))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks nil)

; The natural numbers that words of decimal digits stand for; the first
; result is t if a word is not one.

(define test-file-naturals ((words string-listp))
  :returns (mv (erp booleanp)
               (values nat-listp :hints (("Goal" :induct t))))
  (b* (((when (endp words)) (mv nil nil))
       (value (str::strval (car words)))
       ((unless value) (mv t nil))
       ((mv erp values) (test-file-naturals (cdr words))))
    (mv erp (cons value values)))
  :guard-hints (("Goal" :in-theory (enable string-listp)))
  :hooks nil)


; The directory that mktemp -d printed, if its output is one line with an
; absolute path without spaces whose last component starts with "tmp.";
; otherwise nil.  This is the directory that test-archive-files removes.

(defun test-archive-directory (output)
  (declare (xargs :mode :program))
  (b* ((lines (str::strtok output (list #\Newline #\Return)))
       ((unless (and (consp lines)
                     (atom (cdr lines))))
        nil)
       (dir (car lines))
       (slash (str::strrpos "/" dir))
       ((unless (and slash
                     (str::strprefixp "/" dir)
                     (not (str::strpos " " dir))
                     (str::strprefixp "tmp."
                                      (subseq dir (+ 1 slash) (length dir)))))
        nil))
    dir))

; The texts of files of a directory; nil for a file that cannot be read.

(defun test-archive-read (dir names state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp names)
      (mv nil state)
    (b* ((text (read-file-into-string
                (concatenate 'string dir "/" (car names))))
         ((mv texts state) (test-archive-read dir (cdr names) state)))
      (mv (cons text texts) state))))

; The texts of files of an archive of ../data/tests/, such as
; "16.0.0/NormalizationTest.txt" of "normalization-test.tar.xz".  The first
; result is nil, or a message if a file cannot be read.

(defun test-archive-files (archive names state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((path (concatenate 'string (cbd) "../data/tests/" archive))
       ((mv erp output state) (sys-call+ "mktemp" (list "-d") state))
       (dir (and (not erp)
                 (test-archive-directory output)))
       ((unless dir)
        (mv (msg "Making a temporary directory with mktemp -d failed: ~x0."
                 output)
            nil
            state))
       ((mv tar-erp & state)
        (sys-call+ "tar" (list* "-xf" path "-C" dir names) state))
       ((mv texts state) (if tar-erp
                             (mv nil state)
                           (test-archive-read dir names state)))
       ((mv rm-erp & state) (sys-call+ "rm" (list "-r" dir) state))
       ((when tar-erp)
        (mv (msg "Extracting ~&0 from ~s1 with tar failed (exit status ~
                  ~x2).  Certifying this book needs a tar that reads files ~
                  compressed with xz, such as the tar of macOS, or GNU tar ~
                  with the program xz."
                 names path tar-erp)
            nil
            state))
       ((when rm-erp)
        (mv (msg "Removing the temporary directory ~s0 with rm -r failed ~
                  (exit status ~x1)."
                 dir rm-erp)
            nil
            state))
       ((unless (string-listp texts))
        (mv (msg "Reading ~&0, extracted from ~s1, failed." names path)
            nil
            state)))
    (mv nil texts state)))
