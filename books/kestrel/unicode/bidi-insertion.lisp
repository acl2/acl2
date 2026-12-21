; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "bidi-characters")

(local (include-book "std/lists/top" :dir :system)) ; for more DEFLIST theorems

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The functions of this book are those
; of the statements of the theorems of bidi-insertion-theorem.lisp,
; whose topic, bidi-mark-insertion, is their parent.

(define insert-after-nth ((n natp) elem (x true-listp))
  :returns (new-x true-listp :hyp (true-listp x))
  :parents (bidi-mark-insertion)
  :short "Insert an element in a list
          right after the element at a position."
  :long
  (xdoc::topstring
   (xdoc::p
    "The new element is at position @('n + 1') of the result.
     If @('n') is not a position of the list,
     the result is the list as it is."))
  (b* (((when (endp x)) nil)
       ((when (zp n)) (list* (car x) elem (cdr x))))
    (cons (car x)
          (insert-after-nth (- n 1) elem (cdr x))))
  :hooks nil

  ///

  (defret len-of-insert-after-nth
    (equal (len new-x)
           (if (< (nfix n) (len x))
               (+ 1 (len x))
             (len x)))
    :hints (("Goal" :induct t :in-theory (enable len nfix)))))

;;;;;;;;;;;;;;;;;;;;

(define dup-nth ((n natp) (x true-listp))
  :returns (new-x true-listp :hyp (true-listp x))
  :parents (bidi-mark-insertion)
  :short "Repeat the element at a position of a list
          right after that element."
  :long
  (xdoc::topstring
   (xdoc::p
    "This is @(tsee insert-after-nth) with the element at the position:
     the theorem below.
     If @('n') is not a position of the list,
     the result is the list as it is."))
  (b* (((when (endp x)) nil)
       ((when (zp n)) (list* (car x) (car x) (cdr x))))
    (cons (car x)
          (dup-nth (- n 1) (cdr x))))
  :hooks nil

  ///

  (defret len-of-dup-nth
    (equal (len new-x)
           (if (< (nfix n) (len x))
               (+ 1 (len x))
             (len x)))
    :hints (("Goal" :induct t :in-theory (enable len nfix))))

  (defruled dup-nth-is-insert-after-nth
    (equal (dup-nth n x)
           (insert-after-nth n (nth n x) x))
    :induct t
    :enable (insert-after-nth nth zp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define bidi-mark-base-class-p ((class bidi-class-p))
  :returns (yes/no booleanp)
  :parents (bidi-mark-insertion)
  :short "Check if a bidirectional class is one
          after which a nonspacing mark can be inserted
          without changing the levels of the other characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are the classes @('L') (@('Left_To_Right')),
     @('R') (@('Right_To_Left')), @('AL') (@('Arabic_Letter')),
     @('ON') (@('Other_Neutral')) and @('NSM') (@('Nonspacing_Mark')).
     See @(see bidi-mark-insertion)."))
  (bidi-class-case class
                   :left-to-right t
                   :right-to-left t
                   :arabic-letter t
                   :other-neutral t
                   :nonspacing-mark t
                   :otherwise nil)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-char-mark-base-p ((char bidi-char-p))
  :returns (yes/no booleanp)
  :parents (bidi-mark-insertion)
  :short "Check if a character, as the Unicode Bidirectional Algorithm
          sees it, is one after which a nonspacing mark can be inserted
          without changing the levels of the other characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "Its class must be one of those of @(tsee bidi-mark-base-class-p),
     and it must not be a paired bracket.
     See @(see bidi-mark-insertion)."))
  (and (bidi-mark-base-class-p (bidi-char->class char))
       (equal (bidi-bracket-role-kind (bidi-char->bracket char)) :none))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define bidi-char-insertable-p ((char bidi-char-p) (base bidi-char-p))
  :returns (yes/no booleanp)
  :parents (bidi-mark-insertion)
  :short "Check if a character, as the Unicode Bidirectional Algorithm
          sees it, can be inserted right after another one
          without changing the levels of the other characters."
  :long
  (xdoc::topstring
   (xdoc::p
    "The character must not be a paired bracket,
     and its class must be @('NSM') (@('Nonspacing_Mark'))
     or the class of the character after which it is inserted.
     See @(see bidi-mark-insertion)."))
  (and (equal (bidi-bracket-role-kind (bidi-char->bracket char)) :none)
       (or (equal (bidi-class-kind (bidi-char->class char)) :nonspacing-mark)
           (equal (bidi-char->class char)
                  (bidi-char->class base))))
  :hooks (:fix))
