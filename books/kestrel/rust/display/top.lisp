; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST$")

(include-book "display-lines")
(include-book "display-ordering")
(include-book "display-conversion")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ display
  :parents (rust::rust)
  :short "The display of Rust source code that has text
          running from right to left."
  :long
  (xdoc::topstring
   (xdoc::p
    "A reader of source code sees it as an editor or a terminal displays it,
     and the compiler reads its characters in the order of the file.
     With text that runs from right to left, such as Hebrew or Arabic,
     and with the invisible characters that change the direction of text,
     the two orders can differ, so that the code that is reviewed
     is not the code that is compiled.
     Unicode Technical Standard #55, Unicode Source Code Handling
     (UTS #55), says how source code is to be displayed
     so that they do not differ,
     and the Unicode library of the community books
     has a formal specification of it for any language,
     with the Unicode Bidirectional Algorithm that it rests on.")
   (xdoc::p
    "This directory applies that specification to Rust,
     on the lexemes of the source units of this library
     (see @(see source-units)).
     It is separate from the syntax of Rust,
     which does not depend on the Unicode Bidirectional Algorithm;
     the check of rustc for the characters that change
     the direction of text is there
     (see @(see text-direction-check)).")
   (xdoc::p
    "So far the directory has the lines and the atoms of a source unit,
     which are what UTS #55 displays
     (see @(see display-lines)),
     the order in which the lines are displayed,
     with the findings of the display
     (see @(see display-ordering)),
     and the conversion of a source unit to a text
     that a program without knowledge of source code
     displays in the order of the code,
     with a check that the converted text has the same tokens
     (see @(see display-conversion))."))
  :order-subtopics (display-lines
                    display-ordering
                    display-conversion))
