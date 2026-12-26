; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The examples of the display of source code with nested computer
; languages and of literal text with interspersed syntax
; [UTS #55, Sections 4.1.3 and 4.1.4].
;
; Each example is given twice.  The first is the line as a text of the
; library, with its atoms, its runs and its syntactic elements.  The second
; is the line as the HTML of the specification (revision 5) marks it up,
; with U+2066 LEFT-TO-RIGHT ISOLATE or U+2067 RIGHT-TO-LEFT ISOLATE before
; each element that has the attribute dir, and U+2069 POP DIRECTIONAL
; ISOLATE after it: a browser displays an element with that attribute as
; an isolate.  The two must have the same text, and the Unicode
; Bidirectional Algorithm must display the second in the order that the
; library gives for the first, with the isolates inserted and without.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../source-code-nested-ordering")

(program)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An example that holds in every supported version.

(defmacro assert-in-all-versions (form)
  `(progn (assert-event (let ((ver (version-v16.0.0))) ,form))
          (assert-event (let ((ver (version-v17.0.0))) ,form))
          (assert-event (let ((ver (version-v18.0.0))) ,form))))

; The code points of a string of ASCII characters.

(defun codes (chars)
  (if (endp chars)
      nil
    (cons (char-code (car chars))
          (codes (cdr chars)))))

(defun ascii (string)
  (codes (coerce string 'list)))

; The text of the library: atoms of three kinds, an atom with a nested
; text, a text in the basic ordering, literal text with interspersed
; syntax, and its runs.

(defun other (cps)
  (nested-atom-plain
   (make-source-atom :code-points cps :kind (source-atom-kind-other))))

(defun white (cps)
  (nested-atom-plain
   (make-source-atom :code-points cps :kind (source-atom-kind-whitespace))))

(defun numeric (cps)
  (nested-atom-plain
   (make-source-atom :code-points cps :kind (source-atom-kind-numeric))))

(defun others (strings)
  (if (endp strings)
      nil
    (cons (other (ascii (car strings)))
          (others (cdr strings)))))

(defun nested (text)
  (make-nested-atom-nested :kind (source-atom-kind-other) :text text))

(defun basic (atoms)
  (nested-text-basic atoms))

(defun interspersed (direction runs)
  (make-nested-text-interspersed :direction direction :runs runs))

(defun literal (cps)
  (nested-run-literal cps))

(defun element (atoms)
  (nested-run-syntax atoms))

; The markup of the specification: an element with dir="ltr",
; and one with dir="rtl".

(defun ltr (cps)
  (cons #x2066 (append cps (list #x2069))))

(defun rtl (cps)
  (cons #x2067 (append cps (list #x2069))))

(defun markup-origins (cps position)
  (cond ((endp cps) nil)
        ((member (car cps) '(#x2066 #x2067 #x2069))
         (cons nil (markup-origins (cdr cps) position)))
        (t (cons position (markup-origins (cdr cps) (+ 1 position))))))

(defun markup-text (cps)
  (source-originals cps (markup-origins cps 0)))

(defun markup-order (cps direction ver)
  (source-origins-of-positions (bidi-display-order cps direction ver)
                               (markup-origins cps 0)))

; The two directions.

(defconst *ltr* (paragraph-direction-left-to-right))

(defconst *rtl* (paragraph-direction-right-to-left))

(defconst *atoms-ltr* (atom-order-left-to-right))

(defconst *atoms-rtl* (atom-order-right-to-left))

; The characters at a list of positions of a text.

(defun characters-at (positions cps)
  (if (endp positions)
      nil
    (cons (nth (car positions) cps)
          (characters-at (cdr positions) cps))))

; The text of the library has the text of the markup,
; and is displayed in the order of the markup,
; with the isolates inserted and without.

(defun same-display (text markup order direction ver)
  (let ((displayed (markup-order markup direction ver)))
    (and (equal (nested-text-code-points text)
                (markup-text markup))
         (equal (nested-ordering-with-isolates-order text order direction ver)
                displayed)
         (equal (nested-ordering-order text order direction ver)
                displayed))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A regular expression: Hebrew letters, an optional comma,
; one or more spaces, and a class of two quotation marks
; [UTS #55, Section 4.1.3, Example 2, and Section 4.1.4, Example 1].

(defconst *google* '(#x5D2 #x5D5 #x5D2 #x5DC))

(defconst *bet-ayin* '(#x5D1 #x5E2))

(defconst *gershayim* '(#x5F4))

(defconst *mem* '(#x5DE))

; The text of the regular expression.

(defconst *regex-text*
  (append *google* (ascii ",?\\s+") *bet-ayin* (ascii "[") *gershayim*
          (ascii "\"]") *mem*))

; In the basic ordering: ten atoms, each in an element with dir="ltr",
; in an element with dir="ltr".

(defconst *regex-basic*
  (basic (list (other *google*)
               (other (ascii ","))
               (other (ascii "?"))
               (other (ascii "\\s"))
               (other (ascii "+"))
               (other *bet-ayin*)
               (other (ascii "["))
               (other (append *gershayim* (ascii "\"")))
               (other (ascii "]"))
               (other *mem*))))

(defconst *regex-basic-markup*
  (ltr (append (ltr *google*)
               (ltr (ascii ","))
               (ltr (ascii "?"))
               (ltr (ascii "\\s"))
               (ltr (ascii "+"))
               (ltr *bet-ayin*)
               (ltr (ascii "["))
               (ltr (append *gershayim* (ascii "\"")))
               (ltr (ascii "]"))
               (ltr *mem*))))

(assert-in-all-versions
 (same-display *regex-basic* *regex-basic-markup* *atoms-ltr* *ltr* ver))

; As literal text with interspersed syntax: three runs of literal text
; and three syntactic elements.  The markup has an element with dir="ltr"
; for each syntactic element, and inside it one for some of its atoms.

(defconst *regex-interspersed*
  (interspersed
   nil
   (list (literal *google*)
         (element (others '("," "?")))
         (element (others '("\\s" "+")))
         (literal *bet-ayin*)
         (element (list (other (ascii "["))
                        (other *gershayim*)
                        (other (ascii "\""))
                        (other (ascii "]"))))
         (literal *mem*))))

(defconst *regex-interspersed-markup*
  (append *google*
          (ltr (append (ascii ",") (ltr (ascii "?"))))
          (ltr (append (ltr (ascii "\\s")) (ascii "+")))
          *bet-ayin*
          (ltr (append (ascii "[")
                       (ltr *gershayim*)
                       (ltr (ascii "\""))
                       (ascii "]")))
          *mem*))

(assert-in-all-versions
 (same-display *regex-interspersed* *regex-interspersed-markup*
               *atoms-ltr* *ltr* ver))

; The three displays of the table of the specification differ.
; As plain text, in a paragraph from left to right, each of the two
; stretches of Hebrew letters is displayed from right to left where it is,
; and the class is displayed from right to left with the second one.
; In the basic ordering, each atom is where it is in the text.
; As literal text with interspersed syntax, the literal text reads
; from right to left, and each syntactic element is at its place in it
; and reads from left to right.

(assert-in-all-versions
 (and (equal (characters-at (bidi-display-order *regex-text* *ltr* ver)
                            *regex-text*)
             (append '(#x5DC #x5D2 #x5D5 #x5D2) (ascii ",?\\s+")
                     '(#x5DE) (ascii "]\"") '(#x5F4) (ascii "[")
                     '(#x5E2 #x5D1)))
      (equal (characters-at (nested-ordering-order *regex-basic* *atoms-ltr*
                                                   *ltr* ver)
                            *regex-text*)
             (append '(#x5DC #x5D2 #x5D5 #x5D2) (ascii ",?\\s+")
                     '(#x5E2 #x5D1) (ascii "[") '(#x5F4) (ascii "\"]")
                     '(#x5DE)))
      (equal (characters-at (nested-ordering-order *regex-interspersed*
                                                   *atoms-ltr* *ltr* ver)
                            *regex-text*)
             (append '(#x5DE) (ascii "[") '(#x5F4) (ascii "\"]")
                     '(#x5E2 #x5D1) (ascii "\\s+,?")
                     '(#x5DC #x5D2 #x5D5 #x5D2)))))

; The regular expression in a line of Python: the text of the string
; literal is an atom with a nested text.

(defconst *regex-line*
  (basic (append (list (other (ascii "terms"))
                       (white (ascii " "))
                       (other (ascii "="))
                       (white (ascii " ")))
                 (others '("re" "." "sub" "(" "r'"))
                 (list (nested *regex-interspersed*))
                 (list (other (ascii "'"))
                       (other (ascii ","))
                       (white (ascii " ")))
                 (others '("'" "Google LLC" "'" ","))
                 (list (white (ascii " ")))
                 (others '("terms" ")")))))

(defconst *regex-line-markup*
  (append (ascii "terms = re.sub(r'")
          *regex-interspersed-markup*
          (ascii "', 'Google LLC', terms)")))

(assert-in-all-versions
 (same-display *regex-line* *regex-line-markup* *atoms-ltr* *ltr* ver))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A document in the JSON format in a string literal of a line of C#:
; the JSON has thirteen atoms in the basic ordering
; [UTS #55, Section 4.1.3, Example 1].

(defconst *json-atoms*
  (list (ascii "{")
        (append (ascii "'") '(#xFDFA) (ascii "'"))
        (ascii ":")
        (append (ascii "'")
                '(#x635 #x644 #x649 #x20 #x627 #x644 #x644 #x647 #x20
                  #x639 #x644 #x64A #x647 #x20 #x648 #x633 #x644 #x645)
                (ascii "'"))
        (ascii ",")
        (append (ascii "'") '(#x2460) (ascii "'"))
        (ascii ":")
        (ascii "'1'")
        (ascii ",")
        (append (ascii "'") '(#x33E3) (ascii "'"))
        (ascii ":")
        (append (ascii "'4") '(#x65E5) (ascii "'"))
        (ascii "}")))

(defun atoms-of (texts)
  (if (endp texts)
      nil
    (cons (other (car texts))
          (atoms-of (cdr texts)))))

(defun ltr-each (texts)
  (if (endp texts)
      nil
    (append (ltr (car texts))
            (ltr-each (cdr texts)))))

(defconst *json-line*
  (basic (list (white (ascii "        "))
               (other (ascii "\""))
               (nested (basic (atoms-of *json-atoms*)))
               (other (ascii "\""))
               (other (ascii ")"))
               (other (ascii ";")))))

(defconst *json-line-markup*
  (append (ascii "        \"")
          (ltr-each *json-atoms*)
          (ascii "\");")))

(assert-in-all-versions
 (same-display *json-line* *json-line-markup* *atoms-ltr* *ltr* ver))

; As plain text the line is displayed in another order.

(assert-in-all-versions
 (not (equal (bidi-display-order (nested-text-code-points *json-line*)
                                 *ltr*
                                 ver)
             (nested-ordering-order *json-line* *atoms-ltr* *ltr* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A string literal of C with an escape sequence
; [UTS #55, Section 4.1.4, Example 2].

(defconst *kilo-start*
  '(#x5E7 #x5D9 #x5DC #x5D5 #x20 #x5D1 #x5D9 #x5EA #x20 #x28 #x5E7))

(defconst *kilo-end* '(#x5D1 #x29))

; In the basic ordering, with the escape sequence as an atom.
; The markup has each delimiter in the element of the text next to it.

(defconst *escape-basic*
  (basic (append (others '("puts" "(" "\""))
                 (list (other *kilo-start*)
                       (other (ascii "\\\""))
                       (other *kilo-end*))
                 (others '("\"" ")" ";")))))

(defconst *escape-basic-markup*
  (append (ascii "puts(")
          (ltr (append (ascii "\"") *kilo-start*))
          (ltr (ascii "\\\""))
          (ltr (append *kilo-end* (ascii "\"")))
          (ascii ");")))

(assert-in-all-versions
 (same-display *escape-basic* *escape-basic-markup* *atoms-ltr* *ltr* ver))

; As literal text with interspersed syntax: the escape sequence
; is a syntactic element.  The markup has the two delimiters
; in the element of the text.

(defconst *escape-interspersed*
  (basic (append (others '("puts" "(" "\""))
                 (list (nested
                        (interspersed
                         nil
                         (list (literal *kilo-start*)
                               (element (others '("\\\"")))
                               (literal *kilo-end*)))))
                 (others '("\"" ")" ";")))))

(defconst *escape-interspersed-markup*
  (append (ascii "puts(")
          (ltr (append (ascii "\"")
                       *kilo-start*
                       (ltr (ascii "\\\""))
                       *kilo-end*
                       (ascii "\"")))
          (ascii ");")))

(assert-in-all-versions
 (same-display *escape-interspersed* *escape-interspersed-markup*
               *atoms-ltr* *ltr* ver))

; The two displays differ.

(assert-in-all-versions
 (not (equal (nested-ordering-order *escape-basic* *atoms-ltr* *ltr* ver)
             (nested-ordering-order *escape-interspersed* *atoms-ltr* *ltr*
                                    ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; A template literal of JavaScript with a placeholder
; [UTS #55, Section 4.1.4, Example 3]: the first line of the example.

(defconst *version-start* '(#x646 #x633 #x62E #x647 #x654 #x20))

(defconst *version-end*
  '(#x20 #x62F #x6CC #x631 #x648 #x632 #x20 #x645 #x646 #x62A #x634 #x631
    #x20 #x634 #x62F))

; In the basic ordering, with the placeholder as an atom.

(defconst *template-basic*
  (basic (append (others '("alert" "(" "`"))
                 (list (other *version-start*)
                       (other (ascii "${[15,1]}"))
                       (other *version-end*))
                 (others '("`" ")" ";")))))

(defconst *template-basic-markup*
  (append (ascii "alert(")
          (ltr (append (ascii "`") *version-start*))
          (ltr (ascii "${[15,1]}"))
          (ltr (append *version-end* (ascii "`")))
          (ascii ");")))

(assert-in-all-versions
 (same-display *template-basic* *template-basic-markup*
               *atoms-ltr* *ltr* ver))

; As literal text with interspersed syntax: the placeholder is a syntactic
; element of seven atoms, two of them numeric atoms.

(defconst *template-interspersed*
  (basic (append (others '("alert" "(" "`"))
                 (list (nested
                        (interspersed
                         nil
                         (list (literal *version-start*)
                               (element (list (other (ascii "${"))
                                              (other (ascii "["))
                                              (numeric (ascii "15"))
                                              (other (ascii ","))
                                              (numeric (ascii "1"))
                                              (other (ascii "]"))
                                              (other (ascii "}"))))
                               (literal *version-end*)))))
                 (others '("`" ")" ";")))))

(defconst *template-interspersed-markup*
  (append (ascii "alert(")
          (ltr (append (ascii "`")
                       *version-start*
                       (ltr (ascii "${[15,1]}"))
                       *version-end*
                       (ascii "`")))
          (ascii ");")))

(assert-in-all-versions
 (same-display *template-interspersed* *template-interspersed-markup*
               *atoms-ltr* *ltr* ver))

(assert-in-all-versions
 (not (equal (nested-ordering-order *template-basic* *atoms-ltr* *ltr* ver)
             (nested-ordering-order *template-interspersed* *atoms-ltr*
                                    *ltr* ver))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; An element of HTML whose attribute dir gives the direction of its text
; [UTS #55, Section 4.1.4, Example 4]: the second line of the example.

(defconst *subsidiary*
  (append (ascii "YouTube ")
          '(#x62A #x627 #x628 #x639 #x629 #x20 #x644 #x634 #x631 #x643 #x629)
          (ascii " Google")))

(defun paragraph-atoms (content)
  (append (list (other (ascii "<"))
                (other (ascii "p"))
                (white (ascii " ")))
          (others '("dir" "=" "\"rtl\"" ">"))
          (list content)
          (others '("</" "p" ">"))))

; In the basic ordering with the atoms from left to right:
; the specification shows the line as plain text.

(defconst *paragraph-basic*
  (basic (paragraph-atoms (other *subsidiary*))))

(defconst *paragraph-text*
  (append (ascii "<p dir=\"rtl\">") *subsidiary* (ascii "</p>")))

(assert-in-all-versions
 (same-display *paragraph-basic* *paragraph-text* *atoms-ltr* *ltr* ver))

; In the basic ordering with the atoms from right to left:
; each of the eleven atoms is in an element with dir="rtl",
; in a block from right to left.

(defconst *paragraph-basic-rtl-markup*
  (append (rtl (ascii "<"))
          (rtl (ascii "p"))
          (rtl (ascii " "))
          (rtl (ascii "dir"))
          (rtl (ascii "="))
          (rtl (ascii "\"rtl\""))
          (rtl (ascii ">"))
          (rtl *subsidiary*)
          (rtl (ascii "</"))
          (rtl (ascii "p"))
          (rtl (ascii ">"))))

(assert-in-all-versions
 (same-display *paragraph-basic* *paragraph-basic-rtl-markup*
               *atoms-rtl* *rtl* ver))

; With the direction that the attribute gives: the text of the element
; is literal text, without syntax in it, whose direction is from right to
; left, and the atoms are from left to right.

(defconst *paragraph-directed*
  (basic (paragraph-atoms
          (nested (interspersed *rtl* (list (literal *subsidiary*)))))))

(defconst *paragraph-directed-markup*
  (append (ascii "<p dir=\"rtl\">") (rtl *subsidiary*) (ascii "</p>")))

(assert-in-all-versions
 (same-display *paragraph-directed* *paragraph-directed-markup*
               *atoms-ltr* *ltr* ver))

; The word YouTube is at the positions 13 to 19 of the line, and the word
; Google at the positions 33 to 38.  In the basic ordering YouTube is
; on the left of the text of the element, right after the tag.
; With the direction of the attribute, Google is there,
; and YouTube is on the right, before the closing tag.

(assert-in-all-versions
 (let ((basic-order (nested-ordering-order *paragraph-basic* *atoms-ltr*
                                           *ltr* ver))
       (directed-order (nested-ordering-order *paragraph-directed*
                                              *atoms-ltr* *ltr* ver)))
   (and (equal (take 20 basic-order)
               '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19))
        (equal (take 19 directed-order)
               '(0 1 2 3 4 5 6 7 8 9 10 11 12 33 34 35 36 37 38))
        (equal (nthcdr 32 directed-order)
               '(13 14 15 16 17 18 19 39 40 41 42)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The regular expression a[bc]d(e|f[g]h)i|j, whose ordering
; [UTS #55, Section 4.1.4] goes through in five steps: a text of three
; atoms in the basic ordering, two of which are literal text with
; interspersed syntax; in the first, a class and a group, each a syntactic
; element; in the group, two alternatives, each literal text again.
; It has no character from right to left, so it is displayed as it is
; stored; with the isolates it has 46 more characters.

(defun letters (string)
  (interspersed nil (list (literal (ascii string)))))

(defconst *regex-of-letters*
  (basic
   (list (nested
          (interspersed
           nil
           (list (literal (ascii "a"))
                 (element (others '("[" "b" "c" "]")))
                 (literal (ascii "d"))
                 (element
                  (list (other (ascii "("))
                        (nested (letters "e"))
                        (other (ascii "|"))
                        (nested
                         (interspersed
                          nil
                          (list (literal (ascii "f"))
                                (element (others '("[" "g" "]")))
                                (literal (ascii "h")))))
                        (other (ascii ")"))))
                 (literal (ascii "i")))))
         (other (ascii "|"))
         (nested (letters "j")))))

(assert-in-all-versions
 (let ((text (ascii "a[bc]d(e|f[g]h)i|j")))
   (and (equal (nested-text-code-points *regex-of-letters*) text)
        (equal (nested-ordering-order *regex-of-letters* *atoms-ltr* *ltr*
                                      ver)
               (bidi-display-order text *ltr* ver))
        (equal (nested-ordering-with-isolates-order *regex-of-letters*
                                                    *atoms-ltr* *ltr* ver)
               (bidi-display-order text *ltr* ver))
        (equal (len (nested-text-with-isolates *regex-of-letters*
                                               *atoms-ltr* ver))
               (+ 46 (len text))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The count of the isolate initiators without a matching PDI is taken
; after the characters are inserted.  The text of a comment has the letter
; a and U+2066 as a nested text of one atom.  The atom gets two U+2069,
; and the comment, whose text then has no isolate initiator without its
; PDI, gets one.

(assert-in-all-versions
 (equal (nested-atom-with-isolates
         (make-nested-atom-nested
          :kind (source-atom-kind-comment-content)
          :text (basic (list (other '(#x61 #x2066)))))
         *atoms-ltr*
         ver)
        '(#x2068 #x2066 #x2066 #x61 #x2066 #x2069 #x2069 #x2069 #x2069)))

; With the count taken in the text as it was, the comment would get one
; more U+2069, which would end the isolate of the line.  In a line with
; that comment and the atoms x and y, with the atoms from right to left,
; the library displays y, x and the comment, from the left; with one more
; U+2069 after the comment, x and y are displayed after it, from left to
; right.

(defconst *open-comment-line*
  (basic (list (make-nested-atom-nested
                :kind (source-atom-kind-comment-content)
                :text (basic (list (other '(#x61 #x2066)))))
               (other (ascii "x"))
               (other (ascii "y")))))

(assert-in-all-versions
 (let* ((cps (nested-text-with-isolates *open-comment-line* *atoms-rtl* ver))
        (origins (nested-text-with-isolates-origins *open-comment-line*
                                                    0 *atoms-rtl* ver))
        (more-cps (append (take 10 cps) '(#x2069) (nthcdr 10 cps)))
        (more-origins (append (take 10 origins) '(nil) (nthcdr 10 origins))))
   (and (equal cps
               '(#x2067
                 #x2068 #x2067 #x2067 #x61 #x2066 #x2069 #x2069 #x2069 #x2069
                 #x2067 #x78 #x2069
                 #x2067 #x79 #x2069
                 #x2069))
        (equal (nested-ordering-with-isolates-order *open-comment-line*
                                                    *atoms-rtl* *ltr* ver)
               '(3 2 1 0))
        (equal (source-origins-of-positions
                (bidi-display-order more-cps *ltr* ver)
                more-origins)
               '(1 0 2 3)))))
