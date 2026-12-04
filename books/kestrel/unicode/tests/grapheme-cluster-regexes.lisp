; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The regular expressions of the grapheme clusters of UAX #29, Table 1b,
; against the rules of UAX #29, Section 3.1.1, in each supported version:
; the clusters that each regular expression determines
; are the clusters of the rules, for the legacy and the extended variant,
; on every line of GraphemeBreakTest.txt,
; on every list of up to four code points
; taken from one code point for each combination of the values
; of Grapheme_Cluster_Break, Indic_Conjunct_Break and Extended_Pictographic,
; and on 3000 longer lists of such code points, chosen at random.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "../grapheme-cluster-regexes")
(include-book "../data/v16.0.0/grapheme-break-test")
(include-book "../data/v17.0.0/grapheme-break-test")
(include-book "../data/v18.0.0/grapheme-break-test")

(acl2::controlled-configuration)

(local (comp t)) ; GCL needs compiled recursion for the full code-point list.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The clusters that the two regular expressions determine
; are the legacy and the extended grapheme clusters of a list.

(define regex-clusters-ok-p ((cps code-point-listp) (ver versionp))
  :returns (yes/no booleanp)
  (and (equal (regex-clusters (legacy-grapheme-cluster-regex ver) cps ver)
              (legacy-grapheme-clusters cps ver))
       (equal (regex-clusters (extended-grapheme-cluster-regex ver) cps ver)
              (grapheme-clusters cps ver)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Every line of GraphemeBreakTest.txt.

(define regex-test-lines-ok-p ((tests true-listp) (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp tests)) t)
       (test (car tests)))
    (and (consp test)
         (code-point-listp (car test))
         (regex-clusters-ok-p (car test) ver)
         (regex-test-lines-ok-p (cdr tests) ver)))
  :hooks nil)

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v16.0.0* (version-v16.0.0)))

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v17.0.0* (version-v17.0.0)))

(assert-event
 (regex-test-lines-ok-p *grapheme-break-test-v18.0.0* (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The rules and the regular expressions see a code point only through
; its Grapheme_Cluster_Break, its Indic_Conjunct_Break,
; and whether it has the property Extended_Pictographic.
; For each combination of these that some code point has,
; the first code point with that combination stands for all of them.

(define property-combination ((cp code-point-p) (ver versionp))
  :returns (combination true-listp)
  (list (code-point-grapheme-cluster-break cp ver)
        (code-point-indic-conjunct-break cp ver)
        (extended-pictographic-p cp ver))
  :hooks nil)

(define representatives-loop ((cps code-point-listp)
                              (ver versionp)
                              (seen true-listp)
                              (reps code-point-listp))
  :returns (new-reps code-point-listp)
  (b* (((when (endp cps)) (code-point-list-fix (rev reps)))
       (cp (car cps))
       (combination (property-combination cp ver))
       ((when (member-equal combination seen))
        (representatives-loop (cdr cps) ver seen reps)))
    (representatives-loop (cdr cps)
                          ver
                          (cons combination seen)
                          (cons cp reps)))
  :hooks nil)

(define representatives ((ver versionp))
  :returns (reps code-point-listp)
  (representatives-loop (all-code-points) ver nil nil)
  :hooks nil)

(defconst *representatives-v16.0.0* (representatives (version-v16.0.0)))
(defconst *representatives-v17.0.0* (representatives (version-v17.0.0)))
(defconst *representatives-v18.0.0* (representatives (version-v18.0.0)))

; Unicode 18.0.0 adds one combination:
; a linker whose Grapheme_Cluster_Break is not Extend.

(assert-event (equal (len *representatives-v16.0.0*) 18))
(assert-event (equal (len *representatives-v17.0.0*) 18))
(assert-event (equal (len *representatives-v18.0.0*) 19))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Every list of up to N representatives:
; each representative in REPS followed by PREFIX,
; and, if N is more than 1, the lists that each of these
; starts after it, with up to N - 1 more representatives in front.

(define all-lists-ok-p ((reps code-point-listp)
                        (all code-point-listp)
                        (prefix code-point-listp)
                        (n natp)
                        (ver versionp))
  :returns (yes/no booleanp)
  (b* (((when (endp reps)) t)
       (cps (cons (car reps) prefix)))
    (and (regex-clusters-ok-p cps ver)
         (or (<= (lnfix n) 1)
             (all-lists-ok-p all all cps (1- (lnfix n)) ver))
         (all-lists-ok-p (cdr reps) all prefix n ver)))
  :measure (acl2::nat-list-measure (list n (len reps)))
  :hints (("Goal" :in-theory (enable nfix len)))
  :hooks nil)

(assert-event
 (all-lists-ok-p *representatives-v16.0.0* *representatives-v16.0.0*
                 nil 4 (version-v16.0.0)))

(assert-event
 (all-lists-ok-p *representatives-v17.0.0* *representatives-v17.0.0*
                 nil 4 (version-v17.0.0)))

(assert-event
 (all-lists-ok-p *representatives-v18.0.0* *representatives-v18.0.0*
                 nil 4 (version-v18.0.0)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Longer lists, chosen with a linear congruential generator:
; each list has from 5 to 16 representatives.

(define next-seed ((seed natp))
  :returns (new-seed natp)
  (nfix (mod (+ (* 1103515245 (lnfix seed)) 12345) 2147483648))
  :hooks nil)

(define random-list ((reps code-point-listp) (n natp) (seed natp))
  :guard (consp reps)
  :returns (mv (cps code-point-listp) (new-seed natp))
  (b* (((when (zp n)) (mv nil (lnfix seed)))
       (seed (next-seed seed))
       (cp (nth (nfix (mod (floor seed 65536) (len reps)))
                (code-point-list-fix reps)))
       ((mv cps seed) (random-list reps (1- n) seed)))
    (mv (cons (code-point-fix cp) cps) seed))
  :verify-guards nil
  :hooks nil)

(define random-lists-ok-p ((count natp)
                           (seed natp)
                           (reps code-point-listp)
                           (ver versionp))
  :guard (consp reps)
  :returns (yes/no booleanp)
  (b* (((when (zp count)) t)
       (seed (next-seed seed))
       (n (+ 5 (nfix (mod (floor seed 65536) 12))))
       ((mv cps seed) (random-list reps n seed)))
    (and (regex-clusters-ok-p cps ver)
         (random-lists-ok-p (1- count) seed reps ver)))
  :verify-guards nil
  :hooks nil)

(assert-event
 (random-lists-ok-p 1000 1 *representatives-v16.0.0* (version-v16.0.0)))

(assert-event
 (random-lists-ok-p 1000 2 *representatives-v17.0.0* (version-v17.0.0)))

(assert-event
 (random-lists-ok-p 1000 3 *representatives-v18.0.0* (version-v18.0.0)))
