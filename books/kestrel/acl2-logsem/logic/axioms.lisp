; ACL2 Logical Semantics
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Alessandro Coglio (www.alessandrocoglio.info)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2LOGSEM")

(include-book "abbreviations")
(include-book "common-lisp-symbols")

(local (include-book "std/lists/sets" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ axioms
  :parents (logic)
  :short "Axioms of the ACL2 logic."
  :long
  (xdoc::topstring
   (xdoc::p
    "Axioms are formulas,
     but many axioms of the ACL2 logic have the form
     @($t \\neq \\mathtt{NIL}$), where @($t$) is a term [PDL:9.1].
     Thus, we define two collections of axioms:
     one consisting of formulas, and one consisting of terms;
     the latter are meant to abbreviate the formula mentioned above
     (see @(tsee form-term)).")
   (xdoc::p
    "The axioms that we formalize here are taken from [PDL] and [impl].
     The two are largely, but not completely, aligned:
     each one has some axioms that the other one does not have,
     and some axioms in both are formulated differently.
     There are a few reasons for this:")
   (xdoc::ul
    (xdoc::li
     "Axioms expressed as formulas (i.e. not as terms) in [PDL]
      are not expressible directly in [impl].")
    (xdoc::li
     "[impl] has evolved since [PDL] was written.")
    (xdoc::li
     "[PDL] and [impl] have different purposes:
      the former is a specification, while the latter is an implementation."))
   (xdoc::p
    "Since our purpose here is to provide a specification,
     we follow primarily [PDL],
     with the necessary extensions and adaptations based on [impl].
     The current formulation is work in progress:
     we expect that some revisions and updates may be needed or useful."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equality-for-equal ()
  :returns (form formp)
  :short "Equality axiom for equality."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is in [PDL:5]; it is not a numbered axiom.
     It is related to the equality axiom schema for functions
     (see @(tsee axiom-schema-equality-for-functions)):
     equality is the (only) built-in predicate of the logic."))
  (b* ((x1y1 (form-eq (?x1) (?y1)))
       (x2y2 (form-eq (?x2) (?y2)))
       (x1x2 (form-eq (?x1) (?x2)))
       (y1y2 (form-eq (?y1) (?y2))))
    (form-imp-list (list x1y1 x2y2 x1x2) y1y2)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-reflexivity ()
  :returns (form formp)
  :short "Reflexivity."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is an axiom schema in [PDL:5],
     but since we have the instantiation rule of inference,
     we can just make it an axiom."))
  (form-eq (?x) (?x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-t-is-not-nil ()
  :returns (form formp)
  :short "Non-equality of @('t') and @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 1 in [PDL:9.1].")
   (xdoc::p
    "This axiom is redundant
     (see @(see redundancy-of-t-is-not-nil))."))
  (form-neq (.t) (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equal-def-t ()
  :returns (form formp)
  :short "Definition of @(tsee equal) when it returns @('t')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 2 in [PDL:9.1]."))
  (form-imp (form-eq (?x) (?y))
            (form-eq (.equal (?x) (?y))
                     (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-equal-def-nil ()
  :returns (form formp)
  :short "Definition of @(tsee equal) when it returns @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 3 in [PDL:9.1]."))
  (form-imp (form-neq (?x) (?y))
            (form-eq (.equal (?x) (?y))
                     (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-if-def-nil ()
  :returns (form formp)
  :short "Definition of @(tsee if) when the test is @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 4 in [PDL:9.1]."))
  (form-imp (form-eq (?x) (.nil))
            (form-eq (.if (?x) (?y) (?z))
                     (?z))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-if-def-not-nil ()
  :returns (form formp)
  :short "Definition of @(tsee if) when the test is not @('nil')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 5 in [PDL:9.1]."))
  (form-imp (form-neq (?x) (.nil))
            (form-eq (.if (?x) (?y) (?z))
                     (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-not-def ()
  :returns (form formp)
  :short "Definition of @(tsee not)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 6 in [PDL:9.1],
     and is isomorphic to the definition of @(tsee not) in [impl]."))
  (form-eq (.not (?p))
           (.if (?p) (.nil) (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-implies-def ()
  :returns (form formp)
  :short "Definition of @(tsee implies)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 7 in [PDL:9.1],
     and is isomorphic to the definition of @(tsee implies) in [impl]."))
  (form-eq (.implies (?p) (?q))
           (.if (?p) (.if (?q) (.t) (.nil)) (.t))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-iff-def ()
  :returns (form formp)
  :short "Definition of @(tsee iff)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 8 in [PDL:9.1],
     and is equivalent, but not isomorphic,
     to the definition of @(tsee iff) in [impl]
     (which uses a nest of @(tsee if)s)."))
  (form-eq (.iff (?p) (?q))
           (.and$ (.implies (?p) (?q)) (.implies (?q) (?p)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-def ()
  :returns (form formp)
  :short "Definition of @(tsee booleanp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 9 in [PDL:9.2],
     and is essentially isomorphic to
     the definition of @(tsee booleanp) in [impl]
     (except that the latter uses @(tsee eq))."))
  (form-eq (.booleanp (?x))
           (.if (.equal (?x) (.t)) (.t) (.equal (?x) (.nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-numberp-def ()
  :returns (form formp)
  :short "Definition of @(tsee acl2-numberp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 11 in [PDL:9.3].
     It has no corresponding function definition in [impl],
     where @(tsee acl2-numberp) is a @(see primitive);
     but it has a corresponding axiom @('acl2-numberp-definition') in [impl],
     which is phrased with @(tsee equal) (i.e. as a term)
     and using @(tsee real/rationalp) and @(tsee complex/complex-rationalp)
     (which expand to @(tsee rationalp) and @(tsee complex-rationalp)
     outside ACL2(r)).")
   (xdoc::p
    "Axiom @('booleanp-acl2-numberp') in [impl]
     should be derivable from this axiom,
     @(tsee axiom-booleanp-complex-rationalp), and
     @(tsee axiom-booleanp-rationalp);
     we plan to prove that."))
  (form-eq (.acl2-numberp (?x))
           (.or$ (.complex-rationalp (?x)) (.rationalp (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-fix-def ()
  :returns (form formp)
  :short "Definition of @(tsee fix)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 18 in [PDL:9.4],
     and is isomorphic to the definition of @(tsee fix) in [impl]."))
  (form-eq (.fix (?x))
           (.if (.acl2-numberp (?x)) (?x) (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-character-listp-def ()
  :returns (form formp)
  :short "Definition of @(tsee character-listp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 53 in [PDL:9.6],
     and is equivalent, but not isomorphic,
     to the definition of @(tsee character-listp) in [impl]
     (which tests @('(atom l)') instead of @('(consp l)'),
     with the two branches swapped,
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.character-listp (?l))
           (.if (.consp (?l))
                (.and$ (.characterp (.car (?l)))
                       (.character-listp (.cdr (?l))))
                (.equal (?l) (.nil)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-member-symbol-name-def ()
  :returns (form formp)
  :short "Definition of @('member-symbol-name')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is essentially axiom 66 in [PDL:9.7]
     (except that the latter uses @(tsee cond) instead of @(tsee if)),
     and is essentially isomorphic to
     the definition of @('member-symbol-name') in [impl]
     (except that the latter tests @('(endp l)')
     instead of @('(not (consp l))'),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.member-symbol-name (?str) (?l))
           (.if (.not (.consp (?l)))
                (.nil)
                (.if (.equal (?str) (.symbol-name (.car (?l))))
                     (?l)
                     (.member-symbol-name (?str) (.cdr (?l)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-atom-def ()
  :returns (form formp)
  :short "Definition of @(tsee atom)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 80.1 in [PDL:9.8],
     and is isomorphic to the definition of @(tsee atom) in [impl]."))
  (form-eq (.atom (?x))
           (.not (.consp (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-make-character-list-def ()
  :returns (form formp)
  :short "Definition of @(tsee make-character-list)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is essentially axiom 80.2 in [PDL:9.8]
     (except that the latter uses @(tsee cond) instead of @(tsee if)),
     and is essentially isomorphic to
     the definition of @(tsee make-character-list) in [impl]
     (except that the latter uses the named constant @('*null-char*'),
     whose value is @('(code-char 0)'),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.make-character-list (?x))
           (.if (.atom (?x))
                (.nil)
                (.if (.characterp (.car (?x)))
                     (.cons (.car (?x))
                            (.make-character-list (.cdr (?x))))
                     (.cons (.code-char (.zero))
                            (.make-character-list (.cdr (?x))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-natp-def ()
  :returns (form formp)
  :short "Definition of @(tsee natp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee natp) in [impl]."))
  (form-eq (.natp (?x))
           (.and$ (.integerp (?x)) (.<= (.zero) (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-posp-def ()
  :returns (form formp)
  :short "Definition of @(tsee posp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee posp) in [impl]."))
  (form-eq (.posp (?x))
           (.and$ (.integerp (?x)) (.< (.zero) (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o-finp-def ()
  :returns (form formp)
  :short "Definition of @(tsee o-finp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee o-finp) in [impl]."))
  (form-eq (.o-finp (?x))
           (.atom (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o-first-expt-def ()
  :returns (form formp)
  :short "Definition of @(tsee o-first-expt)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee o-first-expt) in [impl]."))
  (form-eq (.o-first-expt (?x))
           (.if (.o-finp (?x)) (.zero) (.caar (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o-first-coeff-def ()
  :returns (form formp)
  :short "Definition of @(tsee o-first-coeff)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee o-first-coeff) in [impl]."))
  (form-eq (.o-first-coeff (?x))
           (.if (.o-finp (?x)) (?x) (.cdar (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o-rst-def ()
  :returns (form formp)
  :short "Definition of @(tsee o-rst)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @(tsee o-rst) in [impl]."))
  (form-eq (.o-rst (?x))
           (.cdr (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o<-def ()
  :returns (form formp)
  :short "Definition of @(tsee o<)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to axiom 89 in [PDL:10],
     which defines @('e0-ord-<'):
     [impl] now has @(tsee o<);
     it has evolved since [PDL] was written.
     This axiom is essentially isomorphic to
     the definition of @(tsee o<) in [impl]
     (except that the latter uses @(tsee =) instead of @(tsee equal)
     on the first coefficients,
     it uses @('(o-infp y)') instead of @('(not (o-finp y))'),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.o< (?x) (?y))
           (.if (.o-finp (?x))
                (.or$ (.not (.o-finp (?y)))
                      (.< (?x) (?y)))
                (.if (.o-finp (?y))
                     (.nil)
                     (.if (.not (.equal (.o-first-expt (?x))
                                        (.o-first-expt (?y))))
                          (.o< (.o-first-expt (?x))
                               (.o-first-expt (?y)))
                          (.if (.not (.equal (.o-first-coeff (?x))
                                             (.o-first-coeff (?y))))
                               (.< (.o-first-coeff (?x))
                                   (.o-first-coeff (?y)))
                               (.o< (.o-rst (?x))
                                    (.o-rst (?y)))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-o-p-def ()
  :returns (form formp)
  :short "Definition of @(tsee o-p)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to axiom 90 in [PDL:10],
     which defines @('e0-ordinalp'):
     [impl] now has @(tsee o-p);
     it has evolved since [PDL] was written.
     This axiom is essentially isomorphic to
     the definition of @(tsee o-p) in [impl]
     (except that the latter uses @(tsee eql))."))
  (form-eq (.o-p (?x))
           (.if (.o-finp (?x))
                (.natp (?x))
                (.and$ (.consp (.car (?x)))
                       (.o-p (.o-first-expt (?x)))
                       (.not (.equal (.zero) (.o-first-expt (?x))))
                       (.posp (.o-first-coeff (?x)))
                       (.o-p (.o-rst (?x)))
                       (.o< (.o-first-expt (.o-rst (?x)))
                            (.o-first-expt (?x)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-len-def ()
  :returns (form formp)
  :short "Definition of @(tsee len)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 91 in [PDL:10.1],
     and is isomorphic to the definition of @(tsee len) in [impl]."))
  (form-eq (.len (?x))
           (.if (.consp (?x))
                (.add$ (.one) (.len (.cdr (?x))))
                (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-length-def ()
  :returns (form formp)
  :short "Definition of @(tsee length)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 92 in [PDL:10.1],
     and is isomorphic to the definition of @(tsee length) in [impl]."))
  (form-eq (.length (?x))
           (.if (.stringp (?x))
                (.len (.coerce (?x) (qsym-list)))
                (.len (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-integer-abs-def ()
  :returns (form formp)
  :short "Definition of @('integer-abs')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 93 in [PDL:10.1],
     and is isomorphic to the definition of @('integer-abs') in [impl]."))
  (form-eq (.integer-abs (?x))
           (.if (.integerp (?x))
                (.if (.< (?x) (.zero))
                     (.neg (?x))
                     (?x))
                (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-count-def ()
  :returns (form formp)
  :short "Definition of @(tsee acl2-count)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 94 in [PDL:10.1],
     and is essentially isomorphic to
     the definition of @(tsee acl2-count) in [impl]
     (except that the latter uses
     the macro @(tsee complex/complex-rationalp),
     which expands to @(tsee complex-rationalp) outside ACL2(r))."))
  (form-eq (.acl2-count (?x))
           (.if (.consp (?x))
                (.add$ (.one)
                       (.acl2-count (.car (?x)))
                       (.acl2-count (.cdr (?x))))
                (.if (.rationalp (?x))
                     (.if (.integerp (?x))
                          (.integer-abs (?x))
                          (.add$ (.integer-abs (.numerator (?x)))
                                 (.denominator (?x))))
                     (.if (.complex-rationalp (?x))
                          (.add$ (.one)
                                 (.acl2-count (.realpart (?x)))
                                 (.acl2-count (.imagpart (?x))))
                          (.if (.stringp (?x))
                               (.length (?x))
                               (.zero)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-listp-def ()
  :returns (form formp)
  :short "Definition of @(tsee symbol-listp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is essentially isomorphic to
     the definition of @(tsee symbol-listp) in [impl]
     (except that the latter uses @(tsee eq),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.symbol-listp (?lst))
           (.if (.atom (?lst))
                (.equal (?lst) (.nil))
                (.and$ (.symbolp (.car (?lst)))
                       (.symbol-listp (.cdr (?lst)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-member-equal-def ()
  :returns (form formp)
  :short "Definition of @(tsee member-equal)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is essentially isomorphic to
     the definition of @(tsee member-equal) in [impl]
     (except that the latter tests @('(endp lst)')
     instead of @('(atom lst)'),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.member-equal (?x) (?lst))
           (.if (.atom (?lst))
                (.nil)
                (.if (.equal (?x) (.car (?lst)))
                     (?lst)
                     (.member-equal (?x) (.cdr (?lst)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-no-duplicatesp-equal-def ()
  :returns (form formp)
  :short "Definition of @(tsee no-duplicatesp-equal)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is essentially isomorphic to
     the definition of @(tsee no-duplicatesp-equal) in [impl]
     (except that the latter tests @('(endp l)')
     instead of @('(atom l)'),
     and it uses @(tsee cond) instead of @(tsee if))."))
  (form-eq (.no-duplicatesp-equal (?l))
           (.if (.atom (?l))
                (.t)
                (.if (.member-equal (.car (?l)) (.cdr (?l)))
                     (.nil)
                     (.no-duplicatesp-equal (.cdr (?l)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-bad-atom-def ()
  :returns (form formp)
  :short "Definition of @('bad-atom')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is isomorphic to the definition of @('bad-atom') in [impl]."))
  (form-eq (.bad-atom (?x))
           (.not (.or$ (.consp (?x))
                       (.acl2-numberp (?x))
                       (.symbolp (?x))
                       (.characterp (?x))
                       (.stringp (?x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define formula-axioms ()
  :returns (forms form-listp)
  :short "List of all the axioms expressed as formulas."
  (list$ (axiom-equality-for-equal)
         (axiom-reflexivity)
         (axiom-t-is-not-nil)
         (axiom-equal-def-t)
         (axiom-equal-def-nil)
         (axiom-if-def-nil)
         (axiom-if-def-not-nil)
         (axiom-not-def)
         (axiom-implies-def)
         (axiom-iff-def)
         (axiom-booleanp-def)
         (axiom-acl2-numberp-def)
         (axiom-fix-def)
         (axiom-character-listp-def)
         (axiom-member-symbol-name-def)
         (axiom-atom-def)
         (axiom-make-character-list-def)
         (axiom-natp-def)
         (axiom-posp-def)
         (axiom-o-finp-def)
         (axiom-o-first-expt-def)
         (axiom-o-first-coeff-def)
         (axiom-o-rst-def)
         (axiom-o<-def)
         (axiom-o-p-def)
         (axiom-len-def)
         (axiom-length-def)
         (axiom-integer-abs-def)
         (axiom-acl2-count-def)
         (axiom-symbol-listp-def)
         (axiom-member-equal-def)
         (axiom-no-duplicatesp-equal-def)
         (axiom-bad-atom-def))

  ///

  (defruled formp-when-member-of-formula-axioms
    (implies (member-equal form (formula-axioms))
             (formp form)))

  (in-theory (disable (:e formula-axioms))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-complex-rationalp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee complex-rationalp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first conjunct of axiom 10 in [PDL:9.2],
     and essentially axiom @('booleanp-complex/complex-rationalp') in [impl]
     (except that the latter uses the macro @(tsee complex/complex-rationalp),
     which expands to @(tsee complex-rationalp) outside ACL2(r))."))
  (.booleanp (.complex-rationalp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-rationalp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee rationalp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the second conjunct of axiom 10 in [PDL:9.2],
     and essentially axiom @('booleanp-real/rationalp') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.booleanp (.rationalp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-integerp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee integerp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the third conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-integerp') in [impl]."))
  (.booleanp (.integerp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-equal ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee equal)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the fourth conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-equal') in [impl].")
   (xdoc::p
    "This axiom is redundant
     (see @(see redundancy-of-booleanp-equal))."))
  (.booleanp (.equal (?x) (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-consp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee consp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the fifth conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-consp') in [impl]."))
  (.booleanp (.consp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-symbolp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee symbolp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the sixth conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-symbolp') in [impl]."))
  (.booleanp (.symbolp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-stringp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee stringp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the seventh conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-stringp') in [impl]."))
  (.booleanp (.stringp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-characterp ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @(tsee characterp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the eighth conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-characterp') in [impl]."))
  (.booleanp (.characterp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-< ()
  :returns (term ltermp)
  :short "Boolean-valuedness of less-than."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the ninth conjunct of axiom 10 in [PDL:9.2],
     and axiom @('booleanp-<') in [impl]."))
  (.booleanp (.< (?x) (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-disjoint-complex-rationalp-and-rationalp ()
  :returns (term ltermp)
  :short "Disjointness of @(tsee complex-rationalp) and @(tsee rationalp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 12 in [PDL:9.3].
     It has no corresponding axiom in [impl],
     where this disjointness is built into type sets."))
  (.and$ (.implies (.complex-rationalp (?x)) (.not (.rationalp (?x))))
         (.implies (.rationalp (?x)) (.not (.complex-rationalp (?x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-integer-implies-rational ()
  :returns (term ltermp)
  :short "Inclusion of @(tsee integerp) in @(tsee rationalp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 13 in [PDL:9.3],
     and axiom @('integer-implies-rational') in [impl]."))
  (.implies (.integerp (?x)) (.rationalp (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-disjointness ()
  :returns (term ltermp)
  :short "Pairwise disjointness of
          @(tsee acl2-numberp),
          @(tsee characterp),
          @(tsee consp),
          @(tsee stringp), and
          @(tsee symbolp)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 14 in [PDL:9.3].
     It has no corresponding axiom in [impl],
     where this disjointness is built into type sets."))
  (.and$ (.implies (.acl2-numberp (?x)) (.not (.characterp (?x))))
         (.implies (.acl2-numberp (?x)) (.not (.consp (?x))))
         (.implies (.acl2-numberp (?x)) (.not (.stringp (?x))))
         (.implies (.acl2-numberp (?x)) (.not (.symbolp (?x))))
         (.implies (.characterp (?x)) (.not (.acl2-numberp (?x))))
         (.implies (.characterp (?x)) (.not (.consp (?x))))
         (.implies (.characterp (?x)) (.not (.stringp (?x))))
         (.implies (.characterp (?x)) (.not (.symbolp (?x))))
         (.implies (.consp (?x)) (.not (.acl2-numberp (?x))))
         (.implies (.consp (?x)) (.not (.characterp (?x))))
         (.implies (.consp (?x)) (.not (.stringp (?x))))
         (.implies (.consp (?x)) (.not (.symbolp (?x))))
         (.implies (.stringp (?x)) (.not (.acl2-numberp (?x))))
         (.implies (.stringp (?x)) (.not (.characterp (?x))))
         (.implies (.stringp (?x)) (.not (.consp (?x))))
         (.implies (.stringp (?x)) (.not (.symbolp (?x))))
         (.implies (.symbolp (?x)) (.not (.acl2-numberp (?x))))
         (.implies (.symbolp (?x)) (.not (.characterp (?x))))
         (.implies (.symbolp (?x)) (.not (.consp (?x))))
         (.implies (.symbolp (?x)) (.not (.stringp (?x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-closure ()
  :returns (term ltermp)
  :short "Closure of numbers under the arithmetic operations."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 15 in [PDL:9.4],
     and axiom @('closure') in [impl]."))
  (.and$ (.acl2-numberp (.add$ (?x) (?y)))
         (.acl2-numberp (.mul$ (?x) (?y)))
         (.acl2-numberp (.neg (?x)))
         (.acl2-numberp (.inv (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-associativity-of-+ ()
  :returns (term ltermp)
  :short "Associativity of addition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 16 in [PDL:9.4],
     and axiom @('associativity-of-+') in [impl]."))
  (.equal (.add$ (.add$ (?x) (?y)) (?z))
          (.add$ (?x) (.add$ (?y) (?z)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-commutativity-of-+ ()
  :returns (term ltermp)
  :short "Commutativity of addition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 17 in [PDL:9.4],
     and axiom @('commutativity-of-+') in [impl]."))
  (.equal (.add$ (?x) (?y))
          (.add$ (?y) (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-unicity-of-0 ()
  :returns (term ltermp)
  :short "Additive identity."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 19 in [PDL:9.4],
     and axiom @('unicity-of-0') in [impl]."))
  (.equal (.add$ (.zero) (?x))
          (.fix (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-inverse-of-+ ()
  :returns (term ltermp)
  :short "Additive inverse."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 20 in [PDL:9.4],
     and axiom @('inverse-of-+') in [impl]."))
  (.equal (.add$ (?x) (.neg (?x)))
          (.zero)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-associativity-of-* ()
  :returns (term ltermp)
  :short "Associativity of multiplication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 21 in [PDL:9.4],
     and axiom @('associativity-of-*') in [impl]."))
  (.equal (.mul$ (.mul$ (?x) (?y)) (?z))
          (.mul$ (?x) (.mul$ (?y) (?z)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-commutativity-of-* ()
  :returns (term ltermp)
  :short "Commutativity of multiplication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 22 in [PDL:9.4],
     and axiom @('commutativity-of-*') in [impl]."))
  (.equal (.mul$ (?x) (?y))
          (.mul$ (?y) (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-unicity-of-1 ()
  :returns (term ltermp)
  :short "Multiplicative identity."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 23 in [PDL:9.4],
     and axiom @('unicity-of-1') in [impl]."))
  (.equal (.mul$ (.one) (?x))
          (.fix (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-inverse-of-* ()
  :returns (term ltermp)
  :short "Multiplicative inverse."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 24 in [PDL:9.4],
     and axiom @('inverse-of-*') in [impl]."))
  (.implies (.and$ (.acl2-numberp (?x))
                   (.not (.equal (?x) (.zero))))
            (.equal (.mul$ (?x) (.inv (?x))) (.one))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-distributivity ()
  :returns (term ltermp)
  :short "Distributivity of multiplication over addition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 25 in [PDL:9.4],
     and axiom @('distributivity') in [impl]."))
  (.equal (.mul$ (?x) (.add$ (?y) (?z)))
          (.add$ (.mul$ (?x) (?y)) (.mul$ (?x) (?z)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-<-on-others ()
  :returns (term ltermp)
  :short "Less-than as negativity of the difference."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 26 in [PDL:9.4],
     and axiom @('<-on-others') in [impl]."))
  (.equal (.< (?x) (?y))
          (.< (.add$ (?x) (.neg (?y))) (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-zero ()
  :returns (term ltermp)
  :short "Irreflexivity of less-than at zero."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 27 in [PDL:9.4],
     and axiom @('zero') in [impl]."))
  (.not (.< (.zero) (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-trichotomy ()
  :returns (term ltermp)
  :short "Trichotomy."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 28 in [PDL:9.4],
     and axiom @('trichotomy') in [impl]."))
  (.and$ (.implies (.acl2-numberp (?x))
                   (.or$ (.< (.zero) (?x))
                         (.equal (?x) (.zero))
                         (.< (.zero) (.neg (?x)))))
         (.or$ (.not (.< (.zero) (?x)))
               (.not (.< (.zero) (.neg (?x)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-positive ()
  :returns (term ltermp)
  :short "Positivity of sums of positive numbers
          and of products of positive rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 29 in [PDL:9.4],
     and essentially axiom @('positive') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.and$ (.implies (.and$ (.< (.zero) (?x))
                          (.< (.zero) (?y)))
                   (.< (.zero) (.add$ (?x) (?y))))
         (.implies (.and$ (.rationalp (?x))
                          (.rationalp (?y))
                          (.< (.zero) (?x))
                          (.< (.zero) (?y)))
                   (.< (.zero) (.mul$ (?x) (?y))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-rational-implies1 ()
  :returns (term ltermp)
  :short "Integer numerators and positive integer denominators of rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 30 in [PDL:9.4],
     and axiom @('rational-implies1') in [impl]."))
  (.implies (.rationalp (?x))
            (.and$ (.integerp (.denominator (?x)))
                   (.integerp (.numerator (?x)))
                   (.< (.zero) (.denominator (?x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-rational-implies2 ()
  :returns (term ltermp)
  :short "Rationals as quotients of their numerators and denominators."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 31 in [PDL:9.4],
     and essentially axiom @('rational-implies2') in [impl]
     (except that the latter swaps the two factors)."))
  (.implies (.rationalp (?x))
            (.equal (.mul$ (.numerator (?x)) (.inv (.denominator (?x))))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-complex-implies1 ()
  :returns (term ltermp)
  :short "Rationality of real and imaginary parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 32 in [PDL:9.4],
     and essentially axiom @('complex-implies1') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.and$ (.rationalp (.realpart (?x)))
         (.rationalp (.imagpart (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-complex-definition ()
  :returns (term ltermp)
  :short "Definition of @(tsee complex) on rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 33 in [PDL:9.4],
     and essentially axiom @('complex-definition') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.implies (.and$ (.rationalp (?x))
                   (.rationalp (?y)))
            (.equal (.complex (?x) (?y))
                    (.add$ (?x) (.mul$ (quote-complex 0 1) (?y))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-square-of-i ()
  :returns (term ltermp)
  :short "Square of the imaginary unit."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 34 in [PDL:9.4].
     It has no corresponding axiom in [impl],
     where this equality is built into evaluation."))
  (.equal (.mul$ (quote-complex 0 1) (quote-complex 0 1))
          (quote-int -1)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-nonzero-imagpart ()
  :returns (term ltermp)
  :short "Non-zero imaginary parts of complex rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 35 in [PDL:9.4],
     and essentially axiom @('nonzero-imagpart') in [impl]
     (except that the latter uses
     the macro @(tsee complex/complex-rationalp),
     which expands to @(tsee complex-rationalp) outside ACL2(r))."))
  (.implies (.complex-rationalp (?x))
            (.not (.equal (.zero) (.imagpart (?x))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-realpart-imagpart-elim ()
  :returns (term ltermp)
  :short "Reconstruction of numbers from their real and imaginary parts."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 36 in [PDL:9.4],
     and axiom @('realpart-imagpart-elim') in [impl]."))
  (.implies (.acl2-numberp (?x))
            (.equal (.complex (.realpart (?x)) (.imagpart (?x))) (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-realpart-complex ()
  :returns (term ltermp)
  :short "Real part of @(tsee complex) on rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 37 in [PDL:9.4],
     and essentially axiom @('realpart-complex') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.implies (.and$ (.rationalp (?x))
                   (.rationalp (?y)))
            (.equal (.realpart (.complex (?x) (?y)))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-imagpart-complex ()
  :returns (term ltermp)
  :short "Imaginary part of @(tsee complex) on rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 38 in [PDL:9.4],
     and essentially axiom @('imagpart-complex') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.implies (.and$ (.rationalp (?x))
                   (.rationalp (?y)))
            (.equal (.imagpart (.complex (?x) (?y)))
                    (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-nonnegative-product ()
  :returns (term ltermp)
  :short "Non-negativity of squares of rationals."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 39 in [PDL:9.4],
     while axiom @('nonnegative-product') in [impl]
     also has the conjunct @('(real/rationalp (* x x))') in the conclusion
     (and uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.implies (.rationalp (?x))
            (.<= (.zero) (.mul$ (?x) (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-integer-0 ()
  :returns (term ltermp)
  :short "Integrality of zero."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 40 in [PDL:9.4],
     and axiom @('integer-0') in [impl]."))
  (.integerp (.zero)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-integer-1 ()
  :returns (term ltermp)
  :short "Integrality of one."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 41 in [PDL:9.4].
     It has no corresponding axiom in [impl],
     where @('integer-1') is a theorem."))
  (.integerp (.one)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-0-<-1 ()
  :returns (term ltermp)
  :short "Ordering of zero and one."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 42 in [PDL:9.4].
     It has no corresponding axiom in [impl],
     where this inequality is built into type sets."))
  (.< (.zero) (.one)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-integer-step ()
  :returns (term ltermp)
  :short "Closure of integers under successor and predecessor."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 43 in [PDL:9.4],
     and axiom @('integer-step') in [impl]."))
  (.implies (.integerp (?x))
            (.and$ (.integerp (.add$ (?x) (.one)))
                   (.integerp (.add$ (?x) (quote-int -1))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-lowest-terms ()
  :returns (term ltermp)
  :short "Numerators and denominators of rationals in lowest terms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 44 in [PDL:9.4],
     and axiom @('lowest-terms') in [impl]."))
  (.implies (.and$ (.integerp (?n))
                   (.rationalp (?x))
                   (.integerp (?r))
                   (.integerp (?q))
                   (.< (.zero) (?n))
                   (.equal (.numerator (?x)) (.mul$ (?n) (?r)))
                   (.equal (.denominator (?x)) (.mul$ (?n) (?q))))
            (.equal (?n) (.one))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-consp-cons ()
  :returns (term ltermp)
  :short "Type of @(tsee cons)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 45 in [PDL:9.5],
     and axiom @('consp-cons') in [impl]."))
  (.consp (.cons (?x) (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-car-cdr-elim ()
  :returns (term ltermp)
  :short "Reconstruction of pairs from their components."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 46 in [PDL:9.5],
     and axiom @('car-cdr-elim') in [impl]."))
  (.implies (.consp (?x))
            (.equal (.cons (.car (?x)) (.cdr (?x))) (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-car-cons ()
  :returns (term ltermp)
  :short "First component of a pair."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 47 in [PDL:9.5],
     and axiom @('car-cons') in [impl]."))
  (.equal (.car (.cons (?x) (?y)))
          (?x)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-cdr-cons ()
  :returns (term ltermp)
  :short "Second component of a pair."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 48 in [PDL:9.5],
     and axiom @('cdr-cons') in [impl]."))
  (.equal (.cdr (.cons (?x) (?y)))
          (?y)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-char-code-type ()
  :returns (term ltermp)
  :short "Type of @(tsee char-code)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 49 in [PDL:9.6],
     while [impl] has two axioms:
     @('natp-char-code'), which corresponds to the first two conjuncts;
     and @('char-code-linear'), which corresponds to the last conjunct."))
  (.and$ (.integerp (.char-code (?x)))
         (.<= (.zero) (.char-code (?x)))
         (.< (.char-code (?x)) (quote-nat 256))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-code-char-type ()
  :returns (term ltermp)
  :short "Type of @(tsee code-char)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 50 in [PDL:9.6],
     and axiom @('code-char-type') in [impl]."))
  (.characterp (.code-char (?n))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-code-char-char-code-is-identity ()
  :returns (term ltermp)
  :short "Inversion of @(tsee char-code) by @(tsee code-char)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 51 in [PDL:9.6],
     and axiom @('code-char-char-code-is-identity') in [impl]."))
  (.implies (.characterp (?c))
            (.equal (.code-char (.char-code (?c))) (?c))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-char-code-code-char-is-identity ()
  :returns (term ltermp)
  :short "Inversion of @(tsee code-char) by @(tsee char-code)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 52 in [PDL:9.6],
     and axiom @('char-code-code-char-is-identity') in [impl]."))
  (.implies (.and$ (.integerp (?n))
                   (.<= (.zero) (?n))
                   (.< (?n) (quote-nat 256)))
            (.equal (.char-code (.code-char (?n))) (?n))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-coerce-inverse-1 ()
  :returns (term ltermp)
  :short "Conversion of character lists to strings and back."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 54 in [PDL:9.6],
     and axiom @('coerce-inverse-1') in [impl]."))
  (.implies (.character-listp (?x))
            (.equal (.coerce (.coerce (?x) (.string)) (qsym-list))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-coerce-inverse-2 ()
  :returns (term ltermp)
  :short "Conversion of strings to character lists and back."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 55 in [PDL:9.6],
     and axiom @('coerce-inverse-2') in [impl]."))
  (.implies (.stringp (?x))
            (.equal (.coerce (.coerce (?x) (qsym-list)) (.string))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-stringp-coerce-to-string ()
  :returns (term ltermp)
  :short "Type of @(tsee coerce) to strings."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 56 in [PDL:9.6],
     and axiom @('stringp-coerce-to-string') in [impl]."))
  (.stringp (.coerce (?x) (.string))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-character-listp-coerce ()
  :returns (term ltermp)
  :short "Type of @(tsee coerce) to lists."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 57 in [PDL:9.6],
     and essentially axiom @('character-listp-coerce') in [impl]
     (except that the latter uses the variable @('str') instead of @('x'))."))
  (.character-listp (.coerce (?x) (qsym-list))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-package-name-pkg-witness-name ()
  :returns (term ltermp)
  :short "Package names of the package witnesses."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to the even-numbered conjuncts of axiom 58 in [PDL:9.7],
     which are about the witness constants of the built-in packages:
     [impl] now has @(tsee pkg-witness);
     it has evolved since [PDL] was written.
     This is axiom @('symbol-package-name-pkg-witness-name') in [impl]."))
  (.equal (.symbol-package-name (.pkg-witness (?pkg-name)))
          (.if (.and$ (.stringp (?pkg-name))
                      (.not (.equal (?pkg-name) (quote-string ""))))
               (?pkg-name)
               (quote-string "ACL2"))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-name-pkg-witness ()
  :returns (term ltermp)
  :short "Names of the package witnesses."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to the odd-numbered conjuncts of axiom 58 in [PDL:9.7],
     which are about the witness constants of the built-in packages:
     [impl] now has @(tsee pkg-witness);
     it has evolved since [PDL] was written.
     This is essentially axiom @('symbol-name-pkg-witness') in [impl]
     (except that the latter uses
     the named constant @('*pkg-witness-name*'))."))
  (.equal (.symbol-name (.pkg-witness (?pkg-name)))
          (quote-string "ACL2-PKG-WITNESS")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-nil-symbol ()
  :returns (term ltermp)
  :short "Link between the @('nil') logic constant
          and the @('nil') quoted constant abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to the first conjunct of axiom 59 in [PDL:9.7],
     which uses the witness constant of the @('LISP') package:
     [impl] now has @(tsee pkg-witness) and the @('COMMON-LISP') package;
     it has evolved since [PDL] was written.
     This axiom is related to axiom @('nil-is-not-circular') in [impl],
     which uses the symbol @('string') instead of the package witness."))
  (.equal (.nil) (qsym-nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-string-symbol ()
  :returns (term ltermp)
  :short "Link between the @('string') logic constant
          and the @('string') quoted constant abbreviation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This corresponds to the second conjunct of axiom 59 in [PDL:9.7],
     which uses the witness constant of the @('LISP') package:
     [impl] now has @(tsee pkg-witness) and the @('COMMON-LISP') package;
     it has evolved since [PDL] was written.
     This axiom is related to axiom @('string-is-not-circular') in [impl],
     which uses @('(intern-in-package-of-symbol 0 0)')
     instead of the package witness."))
  (.equal (.string) (qsym-string)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-stringp-symbol-name ()
  :returns (term ltermp)
  :short "Type of @(tsee symbol-name)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the first conjunct of axiom 60 in [PDL:9.7],
     and axiom @('stringp-symbol-name') in [impl]."))
  (.stringp (.symbol-name (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-stringp-symbol-package-name ()
  :returns (term ltermp)
  :short "Type of @(tsee symbol-package-name)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is the second conjunct of axiom 60 in [PDL:9.7],
     and axiom @('stringp-symbol-package-name') in [impl]."))
  (.stringp (.symbol-package-name (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbolp-intern-in-package-of-symbol ()
  :returns (term ltermp)
  :short "Type of @(tsee intern-in-package-of-symbol)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 61 in [PDL:9.7],
     and axiom @('symbolp-intern-in-package-of-symbol') in [impl]."))
  (.symbolp (.intern-in-package-of-symbol (?x) (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-intern-in-package-of-symbol-symbol-name ()
  :returns (term ltermp)
  :short "Reconstruction of symbols from their names and packages."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 62 in [PDL:9.7],
     and axiom @('intern-in-package-of-symbol-symbol-name') in [impl]."))
  (.implies (.and$ (.symbolp (?x))
                   (.equal (.symbol-package-name (?x))
                           (.symbol-package-name (?y))))
            (.equal (.intern-in-package-of-symbol (.symbol-name (?x)) (?y))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-name-intern-in-package-of-symbol ()
  :returns (term ltermp)
  :short "Names of interned symbols."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 63 in [PDL:9.7],
     and essentially axiom @('symbol-name-intern-in-package-of-symbol')
     in [impl]
     (except that the latter uses the variables @('s') and @('any-symbol')
     instead of @('x') and @('y'))."))
  (.implies (.and$ (.stringp (?x))
                   (.symbolp (?y)))
            (.equal (.symbol-name (.intern-in-package-of-symbol (?x) (?y)))
                    (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-lisp-package ()
  :returns (term ltermp)
  :short "Imports of the @('COMMON-LISP') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL].
     It has no corresponding axiom in [impl],
     where this equality is built into evaluation."))
  (.equal (.pkg-imports (quote-string "COMMON-LISP"))
          (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-keyword-package ()
  :returns (term ltermp)
  :short "Imports of the @('KEYWORD') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('keyword-package') in [impl]."))
  (.equal (.pkg-imports (quote-string "KEYWORD"))
          (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-package ()
  :returns (term ltermp)
  :short "Imports of the @('ACL2') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is essentially axiom @('acl2-package') in [impl]
     (except that the latter uses the named constant
     @(tsee *common-lisp-symbols-from-main-lisp-package*))."))
  (.equal (.pkg-imports (quote-string "ACL2"))
          (.list (quote-symbol-list
                  (common-lisp-symbols-from-main-lisp-package)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-input-channel-package ()
  :returns (term ltermp)
  :short "Imports of the @('ACL2-INPUT-CHANNEL') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('acl2-input-channel-package') in [impl]."))
  (.equal (.pkg-imports (quote-string "ACL2-INPUT-CHANNEL"))
          (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-output-channel-package ()
  :returns (term ltermp)
  :short "Imports of the @('ACL2-OUTPUT-CHANNEL') package."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('acl2-output-channel-package') in [impl]."))
  (.equal (.pkg-imports (quote-string "ACL2-OUTPUT-CHANNEL"))
          (.nil)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-package-name-intern-in-package-of-symbol ()
  :returns (term ltermp)
  :short "Package names of interned symbols
          with names not among the imports."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('symbol-package-name-intern-in-package-of-symbol')
     in [impl].
     Axioms 64, 65, 67, 69, and 70 in [PDL:9.7] follow from this axiom and,
     respectively,
     @(tsee axiom-acl2-input-channel-package),
     @(tsee axiom-acl2-output-channel-package),
     @(tsee axiom-acl2-package),
     @(tsee axiom-keyword-package), and
     @(tsee axiom-lisp-package)
     (the last one with @('COMMON-LISP') instead of @('LISP'))."))
  (.implies (.and$ (.stringp (?x))
                   (.symbolp (?y))
                   (.not (.member-symbol-name
                          (?x)
                          (.pkg-imports (.symbol-package-name (?y))))))
            (.equal (.symbol-package-name
                     (.intern-in-package-of-symbol (?x) (?y)))
                    (.symbol-package-name (?y)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-intern-in-package-of-symbol-is-identity ()
  :returns (term ltermp)
  :short "Interned symbols with names among the imports."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('intern-in-package-of-symbol-is-identity') in [impl].
     Axiom 68 in [PDL:9.7] follows from this axiom and
     @(tsee axiom-acl2-package)
     (with the list of imported symbols in [impl]
     instead of the one in [PDL])."))
  (.implies (.and$ (.stringp (?x))
                   (.symbolp (?y))
                   (.member-symbol-name
                    (?x)
                    (.pkg-imports (.symbol-package-name (?y)))))
            (.equal (.intern-in-package-of-symbol (?x) (?y))
                    (.car (.member-symbol-name
                           (?x)
                           (.pkg-imports (.symbol-package-name (?y))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-+ ()
  :returns (term ltermp)
  :short "Completion of addition."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 71 in [PDL:9.8],
     and axiom @('completion-of-+') in [impl]."))
  (.equal (.add$ (?x) (?y))
          (.if (.acl2-numberp (?x))
               (.if (.acl2-numberp (?y))
                    (.add$ (?x) (?y))
                    (?x))
               (.if (.acl2-numberp (?y))
                    (?y)
                    (.zero)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-* ()
  :returns (term ltermp)
  :short "Completion of multiplication."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 72 in [PDL:9.8],
     and axiom @('completion-of-*') in [impl]."))
  (.equal (.mul$ (?x) (?y))
          (.if (.acl2-numberp (?x))
               (.if (.acl2-numberp (?y))
                    (.mul$ (?x) (?y))
                    (.zero))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-unary-minus ()
  :returns (term ltermp)
  :short "Completion of arithmetic negation."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 73 in [PDL:9.8],
     and axiom @('completion-of-unary-minus') in [impl]."))
  (.equal (.neg (?x))
          (.if (.acl2-numberp (?x))
               (.neg (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-unary-/ ()
  :returns (term ltermp)
  :short "Completion of reciprocal."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 74 in [PDL:9.8],
     and axiom @('completion-of-unary-/') in [impl]."))
  (.equal (.inv (?x))
          (.if (.and$ (.acl2-numberp (?x))
                      (.not (.equal (?x) (.zero))))
               (.inv (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-< ()
  :returns (term ltermp)
  :short "Completion of less-than."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 75 in [PDL:9.8],
     and essentially axiom @('completion-of-<') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.equal (.< (?x) (?y))
          (.if (.and$ (.rationalp (?x))
                      (.rationalp (?y)))
               (.< (?x) (?y))
               (.let (omap::from-alist
                      (list (cons (acl2-lsym "X1")
                                  (.if (.acl2-numberp (?x)) (?x) (.zero)))
                            (cons (acl2-lsym "Y1")
                                  (.if (.acl2-numberp (?y)) (?y) (.zero)))))
                     (.or$ (.< (.realpart (?x1)) (.realpart (?y1)))
                           (.and$ (.equal (.realpart (?x1)) (.realpart (?y1)))
                                  (.< (.imagpart (?x1))
                                      (.imagpart (?y1)))))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-car ()
  :returns (term ltermp)
  :short "Completion of @(tsee car)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 76 in [PDL:9.8],
     and essentially axiom @('completion-of-car') in [impl]
     (except that the latter uses @(tsee cond) instead of @(tsee if))."))
  (.equal (.car (?x))
          (.if (.consp (?x))
               (.car (?x))
               (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-cdr ()
  :returns (term ltermp)
  :short "Completion of @(tsee cdr)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 77 in [PDL:9.8],
     and essentially axiom @('completion-of-cdr') in [impl]
     (except that the latter uses @(tsee cond) instead of @(tsee if))."))
  (.equal (.cdr (?x))
          (.if (.consp (?x))
               (.cdr (?x))
               (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-char-code ()
  :returns (term ltermp)
  :short "Completion of @(tsee char-code)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 78 in [PDL:9.8],
     and axiom @('completion-of-char-code') in [impl]."))
  (.equal (.char-code (?x))
          (.if (.characterp (?x))
               (.char-code (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-code-char ()
  :returns (term ltermp)
  :short "Completion of @(tsee code-char)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 79 in [PDL:9.8],
     and essentially axiom @('completion-of-code-char') in [impl]
     (except that the latter uses the named constant @('*null-char*'),
     whose value is @('(code-char 0)'))."))
  (.equal (.code-char (?x))
          (.if (.and$ (.integerp (?x))
                      (.>= (?x) (.zero))
                      (.< (?x) (quote-nat 256)))
               (.code-char (?x))
               (.code-char (.zero)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-complex ()
  :returns (term ltermp)
  :short "Completion of @(tsee complex)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 80 in [PDL:9.8],
     and essentially axiom @('completion-of-complex') in [impl]
     (except that the latter uses the macro @(tsee real/rationalp),
     which expands to @(tsee rationalp) outside ACL2(r))."))
  (.equal (.complex (?x) (?y))
          (.complex (.if (.rationalp (?x)) (?x) (.zero))
                    (.if (.rationalp (?y)) (?y) (.zero)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-coerce ()
  :returns (term ltermp)
  :short "Completion of @(tsee coerce)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 81 in [PDL:9.8],
     and essentially axiom @('completion-of-coerce') in [impl]
     (except that the latter uses @(tsee cond)
     instead of the outer @(tsee if))."))
  (.equal (.coerce (?x) (?y))
          (.if (.equal (?y) (qsym-list))
               (.if (.stringp (?x))
                    (.coerce (?x) (qsym-list))
                    (.nil))
               (.coerce (.make-character-list (?x))
                        (.string)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-denominator ()
  :returns (term ltermp)
  :short "Completion of @(tsee denominator)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 82 in [PDL:9.8],
     and axiom @('completion-of-denominator') in [impl]."))
  (.equal (.denominator (?x))
          (.if (.rationalp (?x))
               (.denominator (?x))
               (.one))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-imagpart ()
  :returns (term ltermp)
  :short "Completion of @(tsee imagpart)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 83 in [PDL:9.8],
     and axiom @('completion-of-imagpart') in [impl]."))
  (.equal (.imagpart (?x))
          (.if (.acl2-numberp (?x))
               (.imagpart (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-intern-in-package-of-symbol ()
  :returns (term ltermp)
  :short "Completion of @(tsee intern-in-package-of-symbol)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 84 in [PDL:9.8],
     and axiom @('completion-of-intern-in-package-of-symbol') in [impl]."))
  (.equal (.intern-in-package-of-symbol (?x) (?y))
          (.if (.and$ (.stringp (?x))
                      (.symbolp (?y)))
               (.intern-in-package-of-symbol (?x) (?y))
               (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-numerator ()
  :returns (term ltermp)
  :short "Completion of @(tsee numerator)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 85 in [PDL:9.8],
     and axiom @('completion-of-numerator') in [impl]."))
  (.equal (.numerator (?x))
          (.if (.rationalp (?x))
               (.numerator (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-realpart ()
  :returns (term ltermp)
  :short "Completion of @(tsee realpart)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 86 in [PDL:9.8],
     and axiom @('completion-of-realpart') in [impl]."))
  (.equal (.realpart (?x))
          (.if (.acl2-numberp (?x))
               (.realpart (?x))
               (.zero))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-symbol-name ()
  :returns (term ltermp)
  :short "Completion of @(tsee symbol-name)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 87 in [PDL:9.8],
     and axiom @('completion-of-symbol-name') in [impl]."))
  (.equal (.symbol-name (?x))
          (.if (.symbolp (?x))
               (.symbol-name (?x))
               (quote-string ""))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-symbol-package-name ()
  :returns (term ltermp)
  :short "Completion of @(tsee symbol-package-name)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 88 in [PDL:9.8],
     and axiom @('completion-of-symbol-package-name') in [impl]."))
  (.equal (.symbol-package-name (?x))
          (.if (.symbolp (?x))
               (.symbol-package-name (?x))
               (quote-string ""))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-acl2-count-type ()
  :returns (term ltermp)
  :short "Type of @(tsee acl2-count)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is axiom 95 in [PDL:10.1].
     It has no corresponding axiom in [impl],
     where this fact is the type prescription of @(tsee acl2-count)."))
  (.and$ (.integerp (.acl2-count (?x)))
         (.<= (.zero) (.acl2-count (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-completion-of-pkg-imports ()
  :returns (term ltermp)
  :short "Completion of @(tsee pkg-imports)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('completion-of-pkg-imports') in [impl]."))
  (.equal (.pkg-imports (?x))
          (.if (.stringp (?x))
               (.pkg-imports (?x))
               (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbol-listp-pkg-imports ()
  :returns (term ltermp)
  :short "Type of @(tsee pkg-imports)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('symbol-listp-pkg-imports') in [impl]."))
  (.symbol-listp (.pkg-imports (?pkg))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-no-duplicatesp-eq-pkg-imports ()
  :returns (term ltermp)
  :short "Absence of duplicates in the imports of packages."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is essentially axiom @('no-duplicatesp-eq-pkg-imports') in [impl]
     (except that the latter uses the macro @(tsee no-duplicatesp-eq),
     which is logically @(tsee no-duplicatesp-equal))."))
  (.no-duplicatesp-equal (.pkg-imports (?pkg))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-symbolp-pkg-witness ()
  :returns (term ltermp)
  :short "Type of @(tsee pkg-witness)."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('symbolp-pkg-witness') in [impl]."))
  (.symbolp (.pkg-witness (?x))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-booleanp-bad-atom<= ()
  :returns (term ltermp)
  :short "Boolean-valuedness of @('bad-atom<=')."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('booleanp-bad-atom<=') in [impl]."))
  (.or$ (.equal (.bad-atom<= (?x) (?y)) (.t))
        (.equal (.bad-atom<= (?x) (?y)) (.nil))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-bad-atom<=-antisymmetric ()
  :returns (term ltermp)
  :short "Antisymmetry of @('bad-atom<=') on bad atoms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('bad-atom<=-antisymmetric') in [impl]."))
  (.implies (.and$ (.bad-atom (?x))
                   (.bad-atom (?y))
                   (.bad-atom<= (?x) (?y))
                   (.bad-atom<= (?y) (?x)))
            (.equal (?x) (?y))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-bad-atom<=-transitive ()
  :returns (term ltermp)
  :short "Transitivity of @('bad-atom<=') on bad atoms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('bad-atom<=-transitive') in [impl]."))
  (.implies (.and$ (.bad-atom<= (?x) (?y))
                   (.bad-atom<= (?y) (?z))
                   (.bad-atom (?x))
                   (.bad-atom (?y))
                   (.bad-atom (?z)))
            (.bad-atom<= (?x) (?z))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define axiom-bad-atom<=-total ()
  :returns (term ltermp)
  :short "Totality of @('bad-atom<=') on bad atoms."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is not in [PDL];
     it is axiom @('bad-atom<=-total') in [impl]."))
  (.implies (.and$ (.bad-atom (?x))
                   (.bad-atom (?y)))
            (.or$ (.bad-atom<= (?x) (?y))
                  (.bad-atom<= (?y) (?x)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define term-axioms ()
  :returns (terms lterm-listp)
  :short "List of all the axioms expressed as terms."
  (list$ (axiom-booleanp-complex-rationalp)
         (axiom-booleanp-rationalp)
         (axiom-booleanp-integerp)
         (axiom-booleanp-equal)
         (axiom-booleanp-consp)
         (axiom-booleanp-symbolp)
         (axiom-booleanp-stringp)
         (axiom-booleanp-characterp)
         (axiom-booleanp-<)
         (axiom-disjoint-complex-rationalp-and-rationalp)
         (axiom-integer-implies-rational)
         (axiom-disjointness)
         (axiom-closure)
         (axiom-associativity-of-+)
         (axiom-commutativity-of-+)
         (axiom-unicity-of-0)
         (axiom-inverse-of-+)
         (axiom-associativity-of-*)
         (axiom-commutativity-of-*)
         (axiom-unicity-of-1)
         (axiom-inverse-of-*)
         (axiom-distributivity)
         (axiom-<-on-others)
         (axiom-zero)
         (axiom-trichotomy)
         (axiom-positive)
         (axiom-rational-implies1)
         (axiom-rational-implies2)
         (axiom-complex-implies1)
         (axiom-complex-definition)
         (axiom-square-of-i)
         (axiom-nonzero-imagpart)
         (axiom-realpart-imagpart-elim)
         (axiom-realpart-complex)
         (axiom-imagpart-complex)
         (axiom-nonnegative-product)
         (axiom-integer-0)
         (axiom-integer-1)
         (axiom-0-<-1)
         (axiom-integer-step)
         (axiom-lowest-terms)
         (axiom-consp-cons)
         (axiom-car-cdr-elim)
         (axiom-car-cons)
         (axiom-cdr-cons)
         (axiom-char-code-type)
         (axiom-code-char-type)
         (axiom-code-char-char-code-is-identity)
         (axiom-char-code-code-char-is-identity)
         (axiom-coerce-inverse-1)
         (axiom-coerce-inverse-2)
         (axiom-stringp-coerce-to-string)
         (axiom-character-listp-coerce)
         (axiom-symbol-package-name-pkg-witness-name)
         (axiom-symbol-name-pkg-witness)
         (axiom-nil-symbol)
         (axiom-string-symbol)
         (axiom-stringp-symbol-name)
         (axiom-stringp-symbol-package-name)
         (axiom-symbolp-intern-in-package-of-symbol)
         (axiom-intern-in-package-of-symbol-symbol-name)
         (axiom-symbol-name-intern-in-package-of-symbol)
         (axiom-lisp-package)
         (axiom-keyword-package)
         (axiom-acl2-package)
         (axiom-acl2-input-channel-package)
         (axiom-acl2-output-channel-package)
         (axiom-symbol-package-name-intern-in-package-of-symbol)
         (axiom-intern-in-package-of-symbol-is-identity)
         (axiom-completion-of-+)
         (axiom-completion-of-*)
         (axiom-completion-of-unary-minus)
         (axiom-completion-of-unary-/)
         (axiom-completion-of-<)
         (axiom-completion-of-car)
         (axiom-completion-of-cdr)
         (axiom-completion-of-char-code)
         (axiom-completion-of-code-char)
         (axiom-completion-of-complex)
         (axiom-completion-of-coerce)
         (axiom-completion-of-denominator)
         (axiom-completion-of-imagpart)
         (axiom-completion-of-intern-in-package-of-symbol)
         (axiom-completion-of-numerator)
         (axiom-completion-of-realpart)
         (axiom-completion-of-symbol-name)
         (axiom-completion-of-symbol-package-name)
         (axiom-acl2-count-type)
         (axiom-completion-of-pkg-imports)
         (axiom-symbol-listp-pkg-imports)
         (axiom-no-duplicatesp-eq-pkg-imports)
         (axiom-symbolp-pkg-witness)
         (axiom-booleanp-bad-atom<=)
         (axiom-bad-atom<=-antisymmetric)
         (axiom-bad-atom<=-transitive)
         (axiom-bad-atom<=-total))

  ///

  (defruled ltermp-when-member-of-term-axioms
    (implies (member-equal term (term-axioms))
             (ltermp term)))

  (in-theory (disable (:e term-axioms)))

  (memoize 'term-axioms))
