; C Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)
; Contributing Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C$")

(include-book "../types")

(local (include-book "std/typed-lists/string-listp" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod built-in-fun
  :parents (built-ins)
  :short "Fixtype of information about a built-in function."
  :long
  (xdoc::topstring
   (xdoc::p
    "This consists of
     the name (an ACL2 string),
     the return type,
     and the parameter types."))
  ((name string)
   (ret type)
   (params type-params))
  :pred built-in-funp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist built-in-fun-list
  :parents (built-ins)
  :short "Fixtype of lists of information about built-in functions."
  :elt-type built-in-fun
  :true-listp t
  :elementp-of-nil nil
  :pred built-in-fun-listp)

;;;;;;;;;;

(std::defprojection built-in-fun-list->name ((x built-in-fun-listp))
  :parents (built-ins)
  :returns (names string-listp)
  :short "Lift @(tsee built-in-fun->name) to lists."
  (built-in-fun->name x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod built-in-var
  :parents (built-ins)
  :short "Fixtype of information about a built-in-variable."
  :long
  (xdoc::topstring
   (xdoc::p
    "This consists of
     the name (an ACL2 string)
     and the type."))
  ((name string)
   (type type))
  :pred built-in-varp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist built-in-var-list
  :parents (built-ins)
  :short "Fixtype of lists of information about built-in variables."
  :elt-type built-in-var
  :true-listp t
  :elementp-of-nil nil
  :pred built-in-var-listp)

;;;;;;;;;;

(std::defprojection built-in-var-list->name ((x built-in-var-listp))
  :parents (built-ins)
  :returns (names string-listp)
  :short "Lift @(tsee built-in-var->name) to lists."
  (built-in-var->name x))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod built-in-typedef
  :parents (built-ins)
  :short "Fixtype of information about a built-in @('typedef') name."
  :long
  (xdoc::topstring
   (xdoc::p
    "This consists of
     the name (an ACL2 string)
     and the type that the name denotes."))
  ((name string)
   (type type))
  :pred built-in-typedefp)

;;;;;;;;;;;;;;;;;;;;

(fty::deflist built-in-typedef-list
  :parents (built-ins)
  :short "Fixtype of lists of information about built-in @('typedef') names."
  :elt-type built-in-typedef
  :true-listp t
  :elementp-of-nil nil
  :pred built-in-typedef-listp)

;;;;;;;;;;

(std::defprojection built-in-typedef-list->name ((x built-in-typedef-listp))
  :parents (built-ins)
  :returns (names string-listp)
  :short "Lift @(tsee built-in-typedef->name) to lists."
  (built-in-typedef->name x))
