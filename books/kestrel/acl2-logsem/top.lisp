; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "logic/top")

(include-book "xdoc/defxdoc-plus" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ acl2-logical-semantics
  :parents (acl2::projects acl2::kestrel-books)
  :short "A logical semantics of ACL2."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is work in progress towards
     a formalization, written in ACL2,
     of a logical semantics of the ACL2 language.
     We will start by defining the ACL2 logic,
     then work our way up eventually to the concrete syntax.")
   (xdoc::p
    "This formalization is based on:")
   (xdoc::ul
    (xdoc::li
     "The paper "
     (xdoc::ahref "https://www.cs.utexas.edu/~moore/publications/km97a.pdf"
                  "``A Precise Description of the ACL2 Logic''")
     " by Matt Kaufmann and J Strother Moore,
      which we reference as `[PDL]' in the documentation,
      possibly extended with sub-designations, e.g. `[PDL:Section 3.4]'.")
    (xdoc::li
     "The paper "
     (xdoc::ahref
      "https://www.cs.utexas.edu/~moore/publications/encap-story.pdf"
      "``Structured Theory Development for a Mechanized Logic''")
     " by Matt Kaufmann and J Strother Moore,
      which we reference as `[STD]' in the documentation,
      possibly extended with sub-designations, e.g. `[STD:Section 5.3]'.")
    (xdoc::li
     "The ACL2 "
     (xdoc::ahref "https://github.com/acl2/acl2" "implementation")
     ", which we reference as `[impl]' in the documentation.")))
  :order-subtopics (logic))
