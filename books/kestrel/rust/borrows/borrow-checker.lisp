; Rust Library
;
; Copyright (C) 2027 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "borrow-checking")

(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ borrow-checker
  :parents (borrow-checking)
  :short "A borrow checker."
  :long
  (xdoc::topstring
   (xdoc::p
    "The judgment of borrow checking (see @(see borrow-checking-judgment))
     has a state for each loop,
     which includes what may be the case at the start of any iteration.
     The checker finds these states.
     It starts without any, goes through the function,
     and takes the states that arrive at the loops as the next ones.
     It repeats this until they do not change.
     They only grow, and there are finitely many
     variables, origins, and loans in a function,
     so this ends.
     The errors are then those of the last time."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define find-loop-states ((item rust$::itemp)
                          (typing adjusted-typingp)
                          (loops loop-state-mapp)
                          (matching matching-envp)
                          (edition editionp)
                          (rules borrow-rulesp)
                          (limit natp))
  :guard (rust$::item-case item :function)
  :returns (mv (found booleanp) (loops loop-state-mapp))
  :hooks nil
  :short "Find the states for the loops of a function,
          going through the function at most some number of times."
  (b* (((when (zp limit)) (mv nil nil))
       (loops (loop-state-map-fix loops))
       (result (borrow-check-function item
                                      typing
                                      loops
                                      matching
                                      edition
                                      rules))
       (new-loops (checking-state->loops result))
       ((when (loop-state-map-included-p new-loops loops)) (mv t loops)))
    (find-loop-states item
                      typing
                      new-loops
                      matching
                      edition
                      rules
                      (1- limit)))
  :measure (nfix limit)
  :hints (("Goal" :in-theory (enable nfix))))

(defval *loop-states-limit*
  :short "How many times the borrow checker goes through a function at most."
  10000)

(define function-borrow-errors ((item rust$::itemp)
                                (typing adjusted-typingp)
                                (matching matching-envp)
                                (edition editionp)
                                (rules borrow-rulesp))
  :guard (rust$::item-case item :function)
  :returns (errors borrow-error-listp)
  :hooks nil
  :short "The errors of borrow checking in a function,
          in the order in which they are found."
  (b* (((mv found loops) (find-loop-states item
                                           typing
                                           nil
                                           matching
                                           edition
                                           rules
                                           *loop-states-limit*))
       ((unless found)
        (list (make-borrow-error :kind (borrow-error-kind-unsupported)
                                 :node nil)))
       (result (borrow-check-function item
                                      typing
                                      loops
                                      matching
                                      edition
                                      rules)))
    (rev (checking-state->errors result))))

(define item-list-borrow-errors ((items rust$::item-listp)
                                 (typings adjusted-typing-listp)
                                 (matching matching-envp)
                                 (edition editionp)
                                 (rules borrow-rulesp))
  :returns (errors borrow-error-listp)
  :hooks nil
  :short "The errors of borrow checking in some items."
  (b* (((when (endp items)) nil)
       (item (rust$::item-fix (car items)))
       (rest (item-list-borrow-errors (cdr items)
                                      (cdr typings)
                                      matching
                                      edition
                                      rules))
       ((unless (rust$::item-case item :function)) rest))
    (append (function-borrow-errors item
                                    (adjusted-part 0 typings)
                                    matching
                                    edition
                                    rules)
            rest))
  :prepwork
  ((defrulel true-listp-when-borrow-error-listp
     (implies (borrow-error-listp x)
              (true-listp x)))))

(define crate-borrow-errors ((crate rust$::cratep)
                             (typings adjusted-typing-listp)
                             (version versionp)
                             (edition editionp)
                             (rules borrow-rulesp))
  :returns (errors borrow-error-listp)
  :hooks nil
  :short "The errors of borrow checking in an adjusted crate
          with the typings of its items."
  (b* ((matching? (crate-matching-env crate version))
       ((unless matching?)
        (list (make-borrow-error :kind (borrow-error-kind-unsupported)
                                 :node nil))))
    (item-list-borrow-errors (rust$::crate->items crate)
                             typings
                             matching?
                             edition
                             rules)))

(define check-crate-borrows ((crate rust$::cratep)
                             (typings adjusted-typing-listp)
                             (version versionp)
                             (edition editionp)
                             (rules borrow-rulesp))
  :returns (yes/no booleanp)
  :hooks nil
  :short "Check the borrows of an adjusted crate."
  (endp (crate-borrow-errors crate typings version edition rules)))
