; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "RUST")

(include-book "../types/types")

(include-book "std/strings/decimal" :dir :system)

(local (include-book "kestrel/typed-lists-light/string-listp" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))
(local (include-book "kestrel/utilities/ordinals" :dir :system))
(local (include-book "std/omaps/delete" :dir :system))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ evaluation-values
  :parents (dynamic-semantics)
  :short "The values of R0, the memory that holds them,
          and the ways in which an evaluation stops."
  :long
  (xdoc::topstring
   (xdoc::p
    "The memory is a map from allocations to values.
     Each local, each parameter, and each temporary is an allocation,
     named by a number that is never used again.
     So a pointer into an allocation that has been freed
     is found to be dangling, whatever was allocated since.")
   (xdoc::p
    "A pointer is an allocation and a path into its value:
     the fields and the indexes that lead to the place that it points to.
     Reading and writing follow the path.
     They are undefined behavior when the allocation has been freed,
     and when the path goes through a variant of an enumeration
     that is no longer the variant of the value there.
     rustc rejects the programs that do this, for their borrows,
     but the static semantics of R0 does not have borrow checking.
     A dangling pointer that is not used is not undefined behavior.")
   (xdoc::p
    "Values have no layout and no bytes, since no program of R0 can see them.
     The numbers of the allocations cannot be seen either:
     R0 does not compare references, or cast them to integers."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The fixtypes come before the controlled configuration,
; under which some of the events that they generate fail.

(fty::deftagsum pointer-step
  :short "Fixtype of the steps of a path into a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "A step goes to an element of an array, by its index;
     to the array of some consecutive elements of an array,
     by the index of the first and their number,
     as the binding @('r') does in the pattern @('[_, ref r @ ..]');
     to a field of a tuple or a struct, by its index;
     or to a field of a variant, by the name of the variant
     and the index of the field.
     The fields of a struct and of a variant have the order of
     the declaration."))
  (:element ((index nat)))
  (:elements ((start nat)
              (length nat)))
  (:field ((index nat)))
  (:variant-field ((variant string)
                   (index nat)))
  :pred pointer-stepp)

(fty::deflist pointer-step-list
  :short "Fixtype of lists of steps of a path into a value."
  :elt-type pointer-step
  :true-listp t
  :elementp-of-nil nil
  :pred pointer-step-listp)

(fty::defprod pointer
  :short "Fixtype of pointers."
  :long
  (xdoc::topstring
   (xdoc::p
    "A pointer has an allocation and a path into its value.
     The path has its innermost step first,
     so a pointer to a field is the pointer to what holds the field
     with one more step at the front of its path."))
  ((allocation nat)
   (path pointer-step-list))
  :pred pointerp)

(fty::deftypes vals

  (fty::deftagsum val
    :short "Fixtype of values."
    :long
    (xdoc::topstring
     (xdoc::p
      "These are:
       an integer, with its type, in whose range it is;
       a boolean;
       a character, by its code point;
       a tuple, among them the unit value, which has no elements;
       an array;
       a struct, with its name and its fields,
       in the order of the declaration;
       a variant of an enumeration, with the name of the enumeration,
       its own name, and its fields, in the order of the declaration;
       and a pointer, for a shared or a mutable reference.")
     (xdoc::p
      "The names of structs, enumerations, and variants are in the values
       since the dynamic semantics has no types:
       to find the field @('x') of a struct,
       it looks up the declaration that the value names."))
    (:int ((type integer-type)
           (value acl2::int :reqfix (integer-wrap value type)))
     :require (integer-in-range-p value type))
    (:bool ((value bool)))
    (:char ((code nat :reqfix (if (char-code-value-p code) code 0)))
     :require (char-code-value-p code))
    (:tuple ((elements val-list)))
    (:array ((elements val-list)))
    (:struct ((name string)
              (fields val-list)))
    (:variant ((enum string)
               (name string)
               (fields val-list)))
    (:pointer ((pointer pointer)))
    :pred valp
    :measure (two-nats-measure (acl2-count x) 1))

  (fty::deflist val-list
    :short "Fixtype of lists of values."
    :elt-type val
    :true-listp t
    :elementp-of-nil nil
    :pred val-listp
    :measure (two-nats-measure (acl2-count x) 0)))

(fty::defoption val-option
  val
  :short "Fixtype of optional values."
  :pred val-optionp)

(fty::defomap allocation-map
  :short "Fixtype of maps from allocations to values."
  :key-type nat
  :val-type val
  :pred allocation-mapp)

(fty::defprod memory
  :short "Fixtype of memories."
  :long
  (xdoc::topstring
   (xdoc::p
    "A memory has the live allocations, with their values,
     and the number of the next allocation.
     An allocation with a smaller number that is not in the map
     has been freed."))
  ((allocations allocation-map)
   (next nat))
  :pred memoryp)

(fty::deftagsum overflow-operation
  :short "Fixtype of the operations on integers that can overflow."
  (:add ())
  (:sub ())
  (:mul ())
  (:div ())
  (:rem ())
  (:neg ())
  (:shl ())
  (:shr ())
  :pred overflow-operationp)

(fty::deftagsum panic-reason
  :short "Fixtype of the reasons of a panic in R0."
  :long
  (xdoc::topstring
   (xdoc::p
    "These are an overflow (see @(see evaluation-operations));
     a division, or a remainder, by zero;
     and an index that is not less than the length of the array."))
  (:overflow ((operation overflow-operation)))
  (:division-by-zero ())
  (:remainder-by-zero ())
  (:index-out-of-bounds ((length nat)
                         (index nat)))
  :pred panic-reasonp)

(fty::deftagsum undefined-reason
  :short "Fixtype of the undefined behaviors of R0
          (see @(see evaluation-values))."
  (:dangling ((allocation nat)))
  (:inactive-variant ((expected string)
                      (active string)))
  :pred undefined-reasonp)

(fty::deftagsum stop
  :short "Fixtype of the ways in which an evaluation stops without a value."
  :long
  (xdoc::topstring
   (xdoc::p
    "A @('break') has its label, or the empty string if it has none,
     and its value, which is the unit value if none is written;
     a @('continue') has its label, or the empty string;
     and a @('return') has its value.
     The loop, the labeled block, or the call that these leave
     goes on from there.")
   (xdoc::p
    "A panic and undefined behavior end the run.")
   (xdoc::p
    "The last two are not in Rust.
     An evaluation is stuck when no rule applies to it,
     as to @('1u8 + true'), with a description of the reason;
     and only the interpreter runs out of fuel."))
  (:break ((label string)
           (value val)))
  (:continue ((label string)))
  (:return ((value val)))
  (:panic ((reason panic-reason)))
  (:undefined ((reason undefined-reason)))
  (:stuck ((info string)))
  (:out-of-fuel ())
  :pred stopp)

(fty::defoption stop-option
  stop
  :short "Fixtype of optional ways in which an evaluation stops:
          none, when it does not."
  :pred stop-optionp)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::controlled-configuration)

; An option that is not nil is a value of its type.
(local (in-theory (enable valp-when-val-optionp)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Values and lists of values.

(define val-unit ()
  :returns (val valp)
  :short "The unit value: the tuple without elements.
          It is also the value returned with a stop, which has no meaning."
  (val-tuple nil))

(define val-list-nth ((index natp) (vals val-listp))
  :returns (val? val-optionp)
  :short "The value at an index of a list, if there is one."
  (cond ((endp vals) nil)
        ((zp index) (val-fix (car vals)))
        (t (val-list-nth (1- index) (cdr vals))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define val-list-update ((index natp) (val valp) (vals val-listp))
  :returns (new-vals val-listp)
  :short "Replace the value at an index of a list, if there is one."
  (cond ((endp vals) nil)
        ((zp index) (cons (val-fix val) (val-list-fix (cdr vals))))
        (t (cons (val-fix (car vals))
                 (val-list-update (1- index) val (cdr vals)))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix)))))
  ///

  (defret len-of-val-list-update
    (equal (len new-vals) (len vals))
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defret val-list-nth-of-val-list-update-same
    (implies (val-list-nth index vals)
             (equal (val-list-nth index new-vals)
                    (val-fix val)))
    :hints (("Goal" :induct t :in-theory (enable val-list-nth)))))

(define val-list-range ((start natp) (length natp) (vals val-listp))
  :returns (range val-listp)
  :short "The values of a list from an index on, as many as a length,
          or fewer if there are fewer."
  (cond ((endp vals) nil)
        ((not (zp start)) (val-list-range (1- start) length (cdr vals)))
        ((zp length) nil)
        (t (cons (val-fix (car vals))
                 (val-list-range 0 (1- length) (cdr vals)))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix))))))

(define val-list-update-range ((start natp)
                               (range val-listp)
                               (vals val-listp))
  :returns (new-vals val-listp)
  :short "Replace the values of a list from an index on
          by those of another list, as many as there are in both."
  (cond ((endp vals) nil)
        ((not (zp start))
         (cons (val-fix (car vals))
               (val-list-update-range (1- start) range (cdr vals))))
        ((endp range) (val-list-fix vals))
        (t (cons (val-fix (car range))
                 (val-list-update-range 0 (cdr range) (cdr vals)))))
  :hooks ((:fix :hints (("Goal" :induct t :in-theory (enable nfix)))))
  ///

  (defret len-of-val-list-update-range
    (equal (len new-vals) (len vals))
    :hints (("Goal" :induct t :in-theory (enable len))))

  (defret val-list-range-of-val-list-update-range-same
    (implies (equal (len (val-list-range start (len range) vals))
                    (len range))
             (equal (val-list-range start (len range) new-vals)
                    (val-list-fix range)))
    :hints (("Goal"
             :induct t
             :expand (len range)
             :in-theory (enable val-list-range len nfix fix)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Paths.

(define val-step-fields ((val valp) (step pointer-stepp))
  :returns (mv (stop? stop-optionp) (fields val-listp) (index natp))
  :short "The values among which a step of a path into a value chooses,
          and the index of the one that it chooses, or of the first of them."
  (pointer-step-case
   step
   :element (val-case val
                      :array (mv nil val.elements step.index)
                      :otherwise (mv (stop-stuck "an index of a non-array")
                                     nil
                                     0))
   :elements (val-case val
                       :array (mv nil val.elements step.start)
                       :otherwise (mv (stop-stuck "a range of a non-array")
                                      nil
                                      0))
   :field (val-case val
                    :tuple (mv nil val.elements step.index)
                    :struct (mv nil val.fields step.index)
                    :otherwise (mv (stop-stuck "a field of a value without")
                                   nil
                                   0))
   :variant-field
   (val-case val
             :variant (if (equal val.name step.variant)
                          (mv nil val.fields step.index)
                        (mv (stop-undefined
                             (make-undefined-reason-inactive-variant
                              :expected step.variant
                              :active val.name))
                            nil
                            0))
             :otherwise (mv (stop-stuck "a variant of a non-enumeration")
                            nil
                            0))))

(define val-with-fields ((val valp) (fields val-listp))
  :returns (new-val valp)
  :short "Replace the elements or the fields of a value, if it has them."
  (val-case val
            :tuple (val-tuple fields)
            :array (val-array fields)
            :struct (change-val-struct val :fields fields)
            :variant (change-val-variant val :fields fields)
            :otherwise (val-fix val)))

(define val-step ((val valp) (step pointer-stepp))
  :returns (mv (stop? stop-optionp) (part valp))
  :short "The part of a value to which a step of a path leads."
  (b* (((mv stop? fields index) (val-step-fields val step))
       ((when stop?) (mv stop? (val-unit)))
       ((when (pointer-step-case step :elements))
        (b* ((length (pointer-step-elements->length step))
             (range (val-list-range index length fields))
             ((unless (equal (len range) length))
              (mv (stop-stuck "a step to elements that do not exist")
                  (val-unit))))
          (mv nil (val-array range))))
       (part? (val-list-nth index fields))
       ((unless part?)
        (mv (stop-stuck "a step to a part that does not exist") (val-unit))))
    (mv nil part?)))

(define val-step-update ((val valp) (step pointer-stepp) (part valp))
  :returns (mv (stop? stop-optionp) (new-val valp))
  :short "Replace the part of a value to which a step of a path leads."
  (b* (((mv stop? &) (val-step val step))
       ((when stop?) (mv stop? (val-fix val)))
       ((mv & fields index) (val-step-fields val step))
       ((when (pointer-step-case step :elements))
        (b* (((unless (and (val-case part :array)
                           (equal (len (val-array->elements part))
                                  (pointer-step-elements->length step))))
              (mv (stop-stuck "a write of elements of another number")
                  (val-fix val))))
          (mv nil
              (val-with-fields val
                               (val-list-update-range
                                index
                                (val-array->elements part)
                                fields))))))
    (mv nil (val-with-fields val (val-list-update index part fields)))))

(define val-at-path ((val valp) (path pointer-step-listp))
  :returns (mv (stop? stop-optionp) (part valp))
  :short "The part of a value at a path."
  (b* (((when (endp path)) (mv nil (val-fix val)))
       ((mv stop? outer) (val-at-path val (cdr path)))
       ((when stop?) (mv stop? (val-unit))))
    (val-step outer (car path)))
  :verify-guards :after-returns)

(define val-update-at-path ((val valp) (path pointer-step-listp) (part valp))
  :returns (mv (stop? stop-optionp) (new-val valp))
  :short "Replace the part of a value at a path."
  (b* (((when (endp path)) (mv nil (val-fix part)))
       ((mv stop? outer) (val-at-path val (cdr path)))
       ((when stop?) (mv stop? (val-fix val)))
       ((mv stop? new-outer) (val-step-update outer (car path) part))
       ((when stop?) (mv stop? (val-fix val))))
    (val-update-at-path val (cdr path) new-outer)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Memory.

(define memory-empty ()
  :returns (mem memoryp)
  :short "The memory without allocations."
  (make-memory :allocations nil :next 0))

(define memory-allocate ((val valp) (mem memoryp))
  :returns (mv (allocation natp :rule-classes (:rewrite :type-prescription))
               (new-mem memoryp))
  :short "Make a new allocation that holds a value."
  (b* (((memory mem) mem))
    (mv mem.next
        (make-memory :allocations (omap::update mem.next
                                                (val-fix val)
                                                mem.allocations)
                     :next (1+ mem.next)))))

(define memory-free ((allocation natp) (mem memoryp))
  :returns (new-mem memoryp)
  :short "Free an allocation."
  (b* (((memory mem) mem))
    (change-memory mem :allocations (omap::delete (lnfix allocation)
                                                  mem.allocations))))

(define memory-allocation ((allocation natp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "The value that an allocation holds."
  :long
  (xdoc::topstring
   (xdoc::p
    "An allocation that has been freed is undefined behavior,
     and one that was never made is stuck."))
  (b* (((memory mem) mem)
       (allocation (lnfix allocation)))
    (cond ((omap::assoc allocation mem.allocations)
           (mv nil (omap::lookup allocation mem.allocations)))
          ((< allocation mem.next)
           (mv (stop-undefined (undefined-reason-dangling allocation))
               (val-unit)))
          (t (mv (stop-stuck "an allocation that was never made")
                 (val-unit))))))

(define memory-read ((pointer pointerp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (val valp))
  :short "Read the value that a pointer points to."
  (b* (((pointer pointer) pointer)
       ((mv stop? whole) (memory-allocation pointer.allocation mem))
       ((when stop?) (mv stop? (val-unit))))
    (val-at-path whole pointer.path)))

(define memory-write ((pointer pointerp) (val valp) (mem memoryp))
  :returns (mv (stop? stop-optionp) (new-mem memoryp))
  :short "Write a value where a pointer points."
  (b* (((memory mem) mem)
       ((pointer pointer) pointer)
       ((mv stop? whole) (memory-allocation pointer.allocation mem))
       ((when stop?) (mv stop? (memory-fix mem)))
       ((mv stop? new-whole) (val-update-at-path whole pointer.path val))
       ((when stop?) (mv stop? (memory-fix mem))))
    (mv nil
        (change-memory mem :allocations (omap::update pointer.allocation
                                                      new-whole
                                                      mem.allocations)))))

;;;;;;;;;;;;;;;;;;;;

; Laws of memory.

(defrule memory-read-of-memory-allocate-new
  :short "A new allocation holds the value that it was made with."
  (b* (((mv allocation new-mem) (memory-allocate val mem)))
    (equal (memory-read (pointer allocation nil) new-mem)
           (mv nil (val-fix val))))
  :enable (memory-allocate
           memory-read
           memory-allocation
           val-at-path
           omap::lookup-of-update))

(defrule memory-read-of-memory-allocate-other
  :short "Making an allocation changes no other."
  (b* (((mv allocation new-mem) (memory-allocate val mem)))
    (implies (not (equal (pointer->allocation pointer) allocation))
             (equal (memory-read pointer new-mem)
                    (memory-read pointer mem))))
  :enable (memory-allocate
           memory-read
           memory-allocation
           omap::lookup-of-update))

(defrule memory-read-of-memory-free-same
  :short "Reading an allocation that was made and is freed
          is undefined behavior."
  (implies (< (pointer->allocation pointer) (memory->next mem))
           (equal (memory-read pointer
                               (memory-free (pointer->allocation pointer) mem))
                  (mv (stop-undefined (undefined-reason-dangling
                                       (pointer->allocation pointer)))
                      (val-unit))))
  :enable (memory-free
           memory-read
           memory-allocation))

(defrule memory-read-of-memory-free-other
  :short "Freeing an allocation changes no other."
  (implies (not (equal (pointer->allocation pointer) (nfix allocation)))
           (equal (memory-read pointer (memory-free allocation mem))
                  (memory-read pointer mem)))
  :enable (memory-free
           memory-read
           memory-allocation))

(defrulel val-at-path-of-val-update-at-path
  (b* (((mv stop? new-val) (val-update-at-path val path part)))
    (implies (not stop?)
             (equal (val-at-path new-val path)
                    (mv nil (val-fix part)))))
  :induct t
  :enable (val-at-path val-update-at-path)
  :prep-lemmas
  ((defrule val-step-of-val-step-update
     (b* (((mv stop? new-val) (val-step-update val step part)))
       (implies (not stop?)
                (equal (val-step new-val step)
                       (mv nil (val-fix part)))))
     :enable (val-step val-step-update val-step-fields val-with-fields))))

(defrule memory-read-of-memory-write-same
  :short "After writing a value where a pointer points,
          reading there gives the value."
  (b* (((mv stop? new-mem) (memory-write pointer val mem)))
    (implies (not stop?)
             (equal (memory-read pointer new-mem)
                    (mv nil (val-fix val)))))
  :enable (memory-read
           memory-write
           memory-allocation
           omap::lookup-of-update))

(defrule memory-read-of-memory-write-other
  :short "Writing into an allocation changes no other."
  (b* (((mv & new-mem) (memory-write pointer1 val mem)))
    (implies (not (equal (pointer->allocation pointer)
                         (pointer->allocation pointer1)))
             (equal (memory-read pointer new-mem)
                    (memory-read pointer mem))))
  :enable (memory-read
           memory-write
           memory-allocation
           omap::lookup-of-update))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Panics.

(define panic-reason-message ((reason panic-reasonp))
  :returns (message stringp)
  :short "The message of a panic, as in rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "The program prints this message.
     It is the same in rustc 1.87.0 and 1.100.0."))
  (panic-reason-case
   reason
   :overflow (str::cat "attempt to "
                       (overflow-operation-case
                        reason.operation
                        :add "add"
                        :sub "subtract"
                        :mul "multiply"
                        :div "divide"
                        :rem "calculate the remainder"
                        :neg "negate"
                        :shl "shift left"
                        :shr "shift right")
                       " with overflow")
   :division-by-zero "attempt to divide by zero"
   :remainder-by-zero
   "attempt to calculate the remainder with a divisor of zero"
   :index-out-of-bounds (str::cat "index out of bounds: the len is "
                                  (str::nat-to-dec-string reason.length)
                                  " but the index is "
                                  (str::nat-to-dec-string reason.index))))
