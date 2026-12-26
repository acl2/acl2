; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "inference-correctness")
(include-book "type-checker-correctness")

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ elaborator
  :parents (type-system)
  :short "The elaborator: inference, checked by the type checker."
  :long
  (xdoc::topstring
   (xdoc::p
    "The elaborator infers the types of a crate,
     writes them in the crate,
     and checks the resulting crate with the type checker.
     It is sound and complete for the judgment of elaboration
     (see @(tsee crate-elaborates-to-p)),
     by the theorems on inference and on the type checker.
     So a crate that it returns is well typed,
     and has the types that rustc's inference gives it."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define elaborate-crate ((crate rust$::cratep)
                         (version versionp)
                         (edition editionp))
  :returns (mv erp (new-crate rust$::cratep))
  :short "Elaborate a crate, for a version of rustc and an edition."
  :long
  (xdoc::topstring
   (xdoc::p
    "An error is that of inference (see @(tsee infer-crate)),
     or @(':outside-r0') if the type checker rejects the crate
     in which the inferred types are written
     (see @(tsee crate-elaborates-to-p)),
     with the span of the type checker's error."))
  (b* (((reterr) (rust$::crate-fix crate))
       ((erp typings) (infer-crate crate version edition))
       (new-crate (crate-elaborate crate typings))
       ((mv erp &) (check-crate new-crate))
       ((when erp)
        (reterr (list :outside-r0
                      (second (true-list-fix erp))
                      "a type that the elaboration does not state"))))
    (retok new-crate)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The type checker decides whether a crate is well typed.

(defruledl crate-types-p-to-check-crate
  (equal (crate-types-p crate nil)
         (not (mv-nth 0 (check-crate crate))))
  :enable (crate-types-p check-crate)
  :use (:instance crate-types-p-suff
                  (typings (mv-nth 1 (check-crate-mode crate nil)))
                  (beyond-r0 nil)))

(defrule elaborate-crate-sound
  :short "The elaborator is sound:
          a crate elaborates to the crate that the elaborator returns."
  (b* (((mv erp new-crate) (elaborate-crate crate version edition)))
    (implies (not erp)
             (crate-elaborates-to-p crate version edition new-crate)))
  :enable (elaborate-crate crate-types-p-to-check-crate)
  :use (:instance crate-elaborates-to-p-suff
                  (typings (mv-nth 1 (infer-crate crate version edition)))
                  (new-crate (mv-nth 1 (elaborate-crate crate
                                                        version
                                                        edition)))))

(defrule elaborate-crate-complete
  :short "The elaborator is complete:
          when a crate elaborates to a crate, the elaborator returns it."
  (implies (crate-elaborates-to-p crate version edition new-crate)
           (equal (elaborate-crate crate version edition)
                  (mv nil (rust$::crate-fix new-crate))))
  :enable (elaborate-crate
           crate-elaborates-to-p
           crate-types-p-to-check-crate))

(defrule crate-elaborates-to-unique
  :short "A crate elaborates to at most one crate,
          in a version and an edition."
  (implies (and (crate-elaborates-to-p crate version edition new-crate1)
                (crate-elaborates-to-p crate version edition new-crate2))
           (equal (rust$::crate-fix new-crate1)
                  (rust$::crate-fix new-crate2)))
  :rule-classes nil
  :use ((:instance elaborate-crate-complete (new-crate new-crate1))
        (:instance elaborate-crate-complete (new-crate new-crate2))))

(defrule crate-types-p-of-elaborate-crate
  :short "The crate that the elaborator returns is well typed."
  (b* (((mv erp new-crate) (elaborate-crate crate version edition)))
    (implies (not erp)
             (crate-types-p new-crate nil)))
  :enable (elaborate-crate crate-types-p-to-check-crate))
