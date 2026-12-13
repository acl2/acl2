; Unicode Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "UNICODE")

(include-book "code-points")

(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

(local (include-book "arithmetic/top" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(acl2::controlled-configuration)

(local (in-theory (enable nfix acl2::pos-fix min fix)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ punycode
  :parents (idna)
  :short "Punycode [RFC 3492], which writes a string of code points
          with the letters, digits and hyphen of ASCII."
  :long
  (xdoc::topstring
   (xdoc::p
    "Domain names are written with ASCII,
     so a label of a domain name that has other characters
     is written as @('xn--') followed by its Punycode [UTS #46, Section 4.2].
     Punycode, the encoding of [RFC 3492], writes a string
     as its basic code points, which are those of ASCII,
     followed by a hyphen if there are any,
     followed by the other code points and their positions,
     each written as a number in base 36 of variable length,
     whose digits are the letters @('a') to @('z') (0 to 25)
     and the digits @('0') to @('9') (26 to 35).")
   (xdoc::p
    "The functions of this book follow the encoding and decoding procedures
     of [RFC 3492, Section 6], with the parameters of Section 5:
     base 36, @('tmin') 1, @('tmax') 26, @('skew') 38, @('damp') 700,
     @('initial_bias') 72 and @('initial_n') 128.
     The two procedures fail on some inputs,
     so each function returns a flag that tells whether it succeeds,
     and the string.
     They are written for any number of code points:
     the integers of ACL2 have no bound,
     so the checks for overflow of [RFC 3492, Section 6.4],
     which are for integers of fixed size, are left out.
     Instead, decoding fails when a value is not a Unicode scalar value,
     that is, when it is above U+10FFFF or a surrogate,
     because [RFC 3492, Section 5] says that the code points
     that Punycode writes are those up to U+10FFFF but the surrogates.
     For the same reason, encoding fails on a surrogate,
     which the test file of [UTS #46] reports with the status code @('A3').
     An implementation whose integers have a fixed size
     also fails where one of its values overflows.")
   (xdoc::p
    "Decoding accepts the letters in either case, as a digit,
     and keeps the basic code points as they are.
     Encoding writes the digits in lower case,
     and does not mark the case of the other code points,
     which [RFC 3492, Appendix A] makes optional."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define punycode-basic-p ((cp code-point-p))
  :returns (yes/no booleanp)
  :short "Check if a code point is a basic code point of Punycode,
          that is, of ASCII."
  (< (code-point-fix cp) #x80)
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(std::deflist punycode-basic-listp (x)
  :guard (code-point-listp x)
  :short "Check that every code point of a list is basic."
  (punycode-basic-p x)
  :elementp-of-nil t)

;;;;;;;;;;;;;;;;;;;;

(define punycode-digit-value ((cp code-point-p))
  :returns (value acl2::maybe-natp)
  :short "The value of a code point as a digit of Punycode,
          or @('nil') if it is not a digit."
  :long
  (xdoc::topstring
   (xdoc::p
    "The letters @('a') to @('z') and @('A') to @('Z')
     are the digits 0 to 25, and the digits @('0') to @('9')
     are the digits 26 to 35 [RFC 3492, Section 5]."))
  (b* ((cp (code-point-fix cp)))
    (cond ((and (<= #x30 cp) (<= cp #x39)) (- cp 22))
          ((and (<= #x41 cp) (<= cp #x5A)) (- cp #x41))
          ((and (<= #x61 cp) (<= cp #x7A)) (- cp #x61))
          (t nil)))
  :hooks (:fix)
  ///
  (defrule punycode-digit-value-type
    (or (natp (punycode-digit-value cp))
        (equal (punycode-digit-value cp) nil))
    :rule-classes :type-prescription)
  (defrule punycode-digit-value-bound
    (implies (punycode-digit-value cp)
             (< (punycode-digit-value cp) 36))
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;

(define punycode-digit-code-point ((digit natp))
  :guard (< digit 36)
  :returns (cp code-point-p
               :hints (("Goal" :in-theory (enable code-point-p))))
  :short "The code point that writes a digit of Punycode:
          @('a') to @('z') for 0 to 25, @('0') to @('9') for 26 to 35."
  (b* ((digit (min (nfix digit) 35)))
    (if (< digit 26)
        (+ #x61 digit)
      (+ 22 digit)))
  :hooks (:fix)
  ///
  (defrule punycode-basic-p-of-punycode-digit-code-point
    (punycode-basic-p (punycode-digit-code-point digit))
    :enable (punycode-basic-p code-point-fix code-point-p)))

;;;;;;;;;;;;;;;;;;;;

(define punycode-threshold ((k natp) (bias natp))
  :returns (threshold posp :rule-classes (:rewrite :type-prescription))
  :short "The threshold @('t') of a digit of Punycode,
          from @('tmin'), 1, to @('tmax'), 26 [RFC 3492, Section 6.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "It is @('tmin') if @('k') is at most @('bias'),
     @('tmax') if @('k') is at least @('bias + tmax'),
     and @('k - bias') otherwise.
     [RFC 3492, Section 6.2] makes the first condition
     @('k <= bias + tmin') with the addition in braces,
     which is optional:
     with @('tmin') 1, both conditions give the same threshold."))
  (b* ((k (nfix k))
       (bias (nfix bias)))
    (cond ((<= k bias) 1)
          ((<= (+ bias 26) k) 26)
          (t (- k bias))))
  :hooks (:fix)
  ///
  (defrule punycode-threshold-bound
    (<= (punycode-threshold k bias) 26)
    :rule-classes :linear))

;;;;;;;;;;;;;;;;;;;;

(define punycode-base-minus ((threshold posp))
  :returns (difference posp :rule-classes (:rewrite :type-prescription))
  :short "The base of Punycode, 36, minus a threshold."
  :long
  (xdoc::topstring
   (xdoc::p
    "A threshold is at most 26 (see @(tsee punycode-threshold)),
     so the difference is at least 10."))
  (- 36 (min (acl2::pos-fix threshold) 26))
  :hooks nil
  ///
  (defrule punycode-base-minus-of-threshold
    (implies (and (posp threshold)
                  (<= threshold 26))
             (equal (+ threshold (punycode-base-minus threshold))
                    36))
    :rule-classes (:rewrite :linear)))

;;;;;;;;;;;;;;;;;;;;

(defrulel punycode-floor-bound
  (implies (and (natp x)
                (posp d))
           (<= (floor x d) x))
  :rule-classes :linear)

(defrulel punycode-mod-bound
  (implies (and (natp x)
                (posp d))
           (< (mod x d) d))
  :rule-classes :linear)

;;;;;;;;;;;;;;;;;;;;

(define punycode-adapt-loop ((delta natp) (k natp))
  :returns (bias natp :rule-classes (:rewrite :type-prescription))
  :short "The loop of the bias adaptation function
          [RFC 3492, Section 6.1]."
  :long
  (xdoc::topstring
   (xdoc::p
    "While @('delta') is above
     @('((base - tmin) * tmax) div 2'), which is 455,
     @('delta') is divided by @('base - tmin'), which is 35,
     and @('base') is added to @('k');
     then the result is
     @('k + (((base - tmin + 1) * delta) div (delta + skew))')."))
  (b* ((delta (nfix delta))
       (k (nfix k)))
    (if (< 455 delta)
        (punycode-adapt-loop (floor delta 35) (+ k 36))
      (+ k (floor (* 36 delta) (+ delta 38)))))
  :measure (nfix delta)
  :hints (("Goal" :in-theory (enable nfix o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define punycode-adapt ((delta natp) (numpoints posp) (firsttime booleanp))
  :returns (bias natp :rule-classes (:rewrite :type-prescription))
  :short "The bias adaptation function [RFC 3492, Section 6.1]."
  (b* ((delta (nfix delta))
       (delta (if firsttime (floor delta 700) (floor delta 2)))
       (delta (+ delta (floor delta (acl2::pos-fix numpoints)))))
    (punycode-adapt-loop delta 0))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define punycode-split ((cps code-point-listp))
  :returns (mv (found booleanp)
               (basic code-point-listp)
               (rest code-point-listp))
  :short "Split a string at its last hyphen, the delimiter of Punycode."
  :long
  (xdoc::topstring
   (xdoc::p
    "If the string has a hyphen, U+002D,
     the result is @('t'), the code points before the last hyphen,
     and the code points after it;
     otherwise it is @('nil'), @('nil') and the whole string."))
  (b* (((when (endp cps)) (mv nil nil nil))
       (cp (code-point-fix (car cps)))
       ((mv found basic rest) (punycode-split (cdr cps)))
       ((when found) (mv t (cons cp basic) rest))
       ((when (equal cp #x2D)) (mv t nil (code-point-list-fix (cdr cps)))))
    (mv nil nil (cons cp (code-point-list-fix (cdr cps)))))
  :hooks (:fix))

;;;;;;;;;;;;;;;;;;;;

(define punycode-decode-integer ((input code-point-listp)
                                 (i natp)
                                 (w posp)
                                 (k posp)
                                 (bias natp))
  :returns (mv (ok booleanp)
               (new-i natp :rule-classes (:rewrite :type-prescription))
               (rest code-point-listp))
  :short "Decode a number of variable length of Punycode,
          adding it to @('i') [RFC 3492, Section 6.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each digit is multiplied by the weight @('w') and added to @('i'),
     until a digit is below its threshold @('t'),
     which is the last digit;
     after each other digit, @('w') is multiplied by @('base - t')
     and @('k') is increased by @('base').
     Decoding fails if the input ends before the last digit
     or if a code point is not a digit.
     The result is whether it succeeds, the new value of @('i'),
     and the code points after the number."))
  (b* (((when (endp input)) (mv nil (nfix i) nil))
       (digit (punycode-digit-value (car input)))
       ((unless digit) (mv nil (nfix i) nil))
       (i (+ (nfix i) (* digit (acl2::pos-fix w))))
       (threshold (punycode-threshold k bias))
       ((when (< digit threshold))
        (mv t i (code-point-list-fix (cdr input)))))
    (punycode-decode-integer (cdr input)
                             i
                             (* (acl2::pos-fix w)
                                (punycode-base-minus threshold))
                             (+ (acl2::pos-fix k) 36)
                             bias))
  :measure (len input)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil
  ///
  (defrule len-of-punycode-decode-integer-rest
    (implies (mv-nth 0 (punycode-decode-integer input i w k bias))
             (< (len (mv-nth 2 (punycode-decode-integer input i w k bias)))
                (len input)))
    :rule-classes :linear
    :induct t
    :enable len)
  (defrule punycode-decode-integer-new-i-bound
    (<= (nfix i) (mv-nth 1 (punycode-decode-integer input i w k bias)))
    :rule-classes :linear
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define punycode-insert ((i natp) (cp code-point-p) (cps code-point-listp))
  :returns (new-cps code-point-listp)
  :short "Insert a code point in a list of code points, at a position."
  (if (or (zp i) (endp cps))
      (cons (code-point-fix cp) (code-point-list-fix cps))
    (cons (code-point-fix (car cps))
          (punycode-insert (1- i) cp (cdr cps))))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define punycode-decode-loop ((input code-point-listp)
                              (output code-point-listp)
                              (n natp)
                              (i natp)
                              (bias natp))
  :returns (mv (ok booleanp)
               (result code-point-listp))
  :short "The main loop of the decoding procedure of Punycode
          [RFC 3492, Section 6.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each number of the input, added to @('i'),
     gives the next code point to insert, @('n'),
     and where to insert it:
     @('n') is increased by @('i div (length(output) + 1)'),
     and the position is @('i mod (length(output) + 1)').
     The bias is adapted after each number.
     Decoding fails where a number fails,
     and where @('n') is not a Unicode scalar value (see @(see punycode))."))
  (b* ((output (code-point-list-fix output))
       ((when (endp input)) (mv t output))
       (oldi (nfix i))
       ((mv ok i rest) (punycode-decode-integer input oldi 1 36 bias))
       ((unless ok) (mv nil nil))
       (count (+ 1 (len output)))
       (bias (punycode-adapt (- i oldi) count (equal oldi 0)))
       (n (+ (nfix n) (floor i count)))
       (i (mod i count))
       ((unless (scalar-value-p n)) (mv nil nil)))
    (punycode-decode-loop rest (punycode-insert i n output) n (+ 1 i) bias))
  :measure (len input)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define punycode-decode ((input code-point-listp))
  :returns (mv (ok booleanp)
               (output code-point-listp))
  :short "Decode a string of Punycode [RFC 3492, Section 6.2]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The code points before the last delimiter, a hyphen,
     are the basic code points of the output,
     and decoding fails if one of them is not basic.
     The delimiter is consumed only if code points come before it:
     the input @('-') has no delimiter for the procedure,
     and fails because @('-') is not a digit.
     The rest of the input is decoded by @(tsee punycode-decode-loop),
     from @('initial_n'), 128, @('i') equal to 0,
     and @('initial_bias'), 72.
     The result is whether decoding succeeds,
     and the output if it does, @('nil') otherwise."))
  (b* (((mv found basic rest) (punycode-split input))
       ((unless (punycode-basic-listp basic)) (mv nil nil))
       (rest (if (and found (consp basic))
                 rest
               (code-point-list-fix input))))
    (punycode-decode-loop rest basic 128 0 72))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define punycode-encode-integer ((q natp) (k posp) (bias natp))
  :returns (digits code-point-listp)
  :short "Encode a number as a number of variable length of Punycode
          [RFC 3492, Section 6.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "While @('q') is at least the threshold @('t'),
     the digit @('t + ((q - t) mod (base - t))') is written,
     @('q') becomes @('(q - t) div (base - t)'),
     and @('k') is increased by @('base');
     then @('q') is written as the last digit."))
  (b* ((q (nfix q))
       (threshold (punycode-threshold k bias))
       (difference (punycode-base-minus threshold)))
    (if (< q threshold)
        (list (punycode-digit-code-point q))
      (cons (punycode-digit-code-point
             (+ threshold (mod (- q threshold) difference)))
            (punycode-encode-integer (floor (- q threshold) difference)
                                     (+ (acl2::pos-fix k) 36)
                                     bias))))
  :measure (nfix q)
  :hints (("Goal" :in-theory (enable nfix o-p o-finp o<)))
  :hooks nil
  ///
  (defrule punycode-basic-listp-of-punycode-encode-integer
    (punycode-basic-listp (punycode-encode-integer q k bias))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define punycode-encode-pass ((cps code-point-listp)
                              (n natp)
                              (delta natp)
                              (bias natp)
                              (h natp)
                              (b natp))
  :returns (mv (output code-point-listp)
               (new-delta natp :rule-classes (:rewrite :type-prescription))
               (new-bias natp :rule-classes (:rewrite :type-prescription))
               (new-h natp :rule-classes (:rewrite :type-prescription)))
  :short "One pass of the encoding procedure of Punycode over the input,
          for the code point @('n') [RFC 3492, Section 6.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each code point of the input in order:
     if it is below @('n'), @('delta') is increased;
     if it is @('n'), @('delta') is written as a number,
     the bias is adapted, @('delta') becomes 0,
     and @('h'), the number of code points written so far, is increased.
     @('b') is the number of basic code points."))
  (b* (((when (endp cps)) (mv nil (nfix delta) (nfix bias) (nfix h)))
       (c (code-point-fix (car cps)))
       (n (nfix n))
       (delta (if (< c n) (+ 1 (nfix delta)) (nfix delta)))
       ((unless (equal c n))
        (punycode-encode-pass (cdr cps) n delta bias h b))
       (digits (punycode-encode-integer delta 36 bias))
       (bias (punycode-adapt delta (+ 1 (nfix h)) (equal (nfix h) (nfix b))))
       ((mv output delta bias h)
        (punycode-encode-pass (cdr cps) n 0 bias (+ 1 (nfix h)) b)))
    (mv (append digits output) delta bias h))
  :hooks nil
  ///
  (defrule true-listp-of-punycode-encode-pass-output
    (true-listp (mv-nth 0 (punycode-encode-pass cps n delta bias h b)))
    :rule-classes :type-prescription
    :induct t)
  (defrule punycode-basic-listp-of-punycode-encode-pass
    (punycode-basic-listp
     (mv-nth 0 (punycode-encode-pass cps n delta bias h b)))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define punycode-encode-loop ((ms code-point-listp)
                              (cps code-point-listp)
                              (n natp)
                              (delta natp)
                              (bias natp)
                              (h natp)
                              (b natp))
  :returns (output code-point-listp)
  :short "The main loop of the encoding procedure of Punycode
          [RFC 3492, Section 6.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The procedure takes the code points of the input that are not basic
     from the smallest up:
     at each step, @('m') is the smallest one that is at least @('n'),
     @('delta') is increased by @('(m - n) * (h + 1)'),
     @('n') becomes @('m'),
     the input is passed over (see @(tsee punycode-encode-pass)),
     and @('delta') and @('n') are increased by one.
     The procedure stops when @('h') reaches the length of the input,
     which is when every code point has been written;
     here @('ms') is the list of the values of @('m'),
     the code points of the input that are not basic,
     without repetitions, in increasing order
     (see @(tsee punycode-non-basic-sorted)),
     and the loop stops at its end."))
  (b* (((when (endp ms)) nil)
       (m (code-point-fix (car ms)))
       (delta (nfix (+ (nfix delta) (* (- m (nfix n)) (+ 1 (nfix h))))))
       ((mv output delta bias h) (punycode-encode-pass cps m delta bias h b)))
    (append output
            (punycode-encode-loop (cdr ms) cps (+ 1 m) (+ 1 delta) bias h b)))
  :hooks nil
  ///
  (defrule punycode-basic-listp-of-punycode-encode-loop
    (punycode-basic-listp (punycode-encode-loop ms cps n delta bias h b))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define punycode-insert-sorted ((cp code-point-p) (sorted code-point-listp))
  :returns (new-sorted code-point-listp)
  :short "Insert a code point in a list of code points in increasing order,
          unless it is in the list."
  (b* ((cp (code-point-fix cp))
       ((when (endp sorted)) (list cp))
       (first (code-point-fix (car sorted))))
    (cond ((< cp first) (cons cp (code-point-list-fix sorted)))
          ((equal cp first) (code-point-list-fix sorted))
          (t (cons first (punycode-insert-sorted cp (cdr sorted))))))
  :measure (len sorted)
  :hints (("Goal" :in-theory (enable len o-p o-finp o<)))
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define punycode-non-basic-sorted ((cps code-point-listp))
  :returns (sorted code-point-listp)
  :short "The code points of a list that are not basic,
          without repetitions, in increasing order."
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (sorted (punycode-non-basic-sorted (cdr cps))))
    (if (punycode-basic-p cp)
        sorted
      (punycode-insert-sorted cp sorted)))
  :verify-guards :after-returns
  :hooks nil)

;;;;;;;;;;;;;;;;;;;;

(define punycode-basic-code-points ((cps code-point-listp))
  :returns (basic code-point-listp)
  :short "The basic code points of a list, in order."
  (b* (((when (endp cps)) nil)
       (cp (code-point-fix (car cps)))
       (rest (punycode-basic-code-points (cdr cps))))
    (if (punycode-basic-p cp) (cons cp rest) rest))
  :hooks nil
  ///
  (defrule punycode-basic-listp-of-punycode-basic-code-points
    (punycode-basic-listp (punycode-basic-code-points cps))
    :induct t))

;;;;;;;;;;;;;;;;;;;;

(define punycode-encode ((cps code-point-listp))
  :returns (mv (ok booleanp)
               (output code-point-listp))
  :short "Encode a string as Punycode [RFC 3492, Section 6.3]."
  :long
  (xdoc::topstring
   (xdoc::p
    "The output is the basic code points of the input, in order,
     followed by a hyphen if there are any,
     followed by the numbers of @(tsee punycode-encode-loop),
     from @('initial_n'), 128, @('delta') equal to 0,
     @('initial_bias'), 72, and @('h') and @('b')
     equal to the number of basic code points.
     Encoding fails on a surrogate (see @(see punycode));
     the result is whether it succeeds,
     and the output if it does, @('nil') otherwise."))
  (b* (((unless (scalar-value-listp cps)) (mv nil nil))
       (cps (code-point-list-fix cps))
       (basic (punycode-basic-code-points cps))
       (b (len basic))
       (head (if (consp basic) (append basic (list #x2D)) nil)))
    (mv t (append head
                  (punycode-encode-loop (punycode-non-basic-sorted cps)
                                        cps 128 0 72 b b))))
  :hooks nil
  ///
  (defrule punycode-basic-listp-of-punycode-encode
    (punycode-basic-listp (mv-nth 1 (punycode-encode cps)))
    :enable punycode-basic-p))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defsection punycode-examples
  :short "Examples of Punycode."
  :long
  (xdoc::topstring
   (xdoc::p
    "Three of the sample strings of [RFC 3492, Section 7.1]:
     (A), a question in Arabic (Egyptian),
     is written @('egbpdaj6bu4bxfgehfvwxn');
     (B), the same question in Chinese (simplified),
     @('ihqwcrb4cv8a8dqg056pqjye');
     and (L), a Japanese name with the basic code points
     @('3') and @('B'), @('3B-ww4c5e180e575a65lsy2b').
     The examples of [UTS #46, Section 4.5, Table 2]:
     @('blo-7ka') is @('blo') with U+00DF LATIN SMALL LETTER SHARP S,
     @('tda') is U+00FC LATIN SMALL LETTER U WITH DIAERESIS,
     @('u-ccb') is @('u') with U+0308 COMBINING DIAERESIS,
     @('a-ecp') is @('a') with U+2488 DIGIT ONE FULL STOP,
     and @('0') is not Punycode, because @('0') alone is the digit 26,
     which is not the last digit of a number.
     Each string decodes back to its code points.
     A surrogate cannot be encoded."))

  (defconst *punycode-sample-a*
    '(#x0644 #x064A #x0647 #x0645 #x0627 #x0628 #x062A #x0643 #x0644
      #x0645 #x0648 #x0634 #x0639 #x0631 #x0628 #x064A #x061F))

  (defconst *punycode-sample-b*
    '(#x4ED6 #x4EEC #x4E3A #x4EC0 #x4E48 #x4E0D #x8BF4 #x4E2D #x6587))

  (defconst *punycode-sample-l*
    '(#x0033 #x5E74 #x0042 #x7D44 #x91D1 #x516B #x5148 #x751F))

  (defrule punycode-examples
    (and (equal (mv-list 2 (punycode-encode *punycode-sample-a*))
                (list t (acl2::string=>nats "egbpdaj6bu4bxfgehfvwxn")))
         (equal (mv-list 2 (punycode-decode
                            (acl2::string=>nats "egbpdaj6bu4bxfgehfvwxn")))
                (list t *punycode-sample-a*))
         (equal (mv-list 2 (punycode-encode *punycode-sample-b*))
                (list t (acl2::string=>nats "ihqwcrb4cv8a8dqg056pqjye")))
         (equal (mv-list 2 (punycode-decode
                            (acl2::string=>nats "ihqwcrb4cv8a8dqg056pqjye")))
                (list t *punycode-sample-b*))
         (equal (mv-list 2 (punycode-encode *punycode-sample-l*))
                (list t (acl2::string=>nats "3B-ww4c5e180e575a65lsy2b")))
         (equal (mv-list 2 (punycode-decode
                            (acl2::string=>nats "3B-ww4c5e180e575a65lsy2b")))
                (list t *punycode-sample-l*))
         (equal (mv-list 2 (punycode-encode '(#x62 #x6C #x6F #xDF)))
                (list t (acl2::string=>nats "blo-7ka")))
         (equal (mv-list 2 (punycode-decode (acl2::string=>nats "blo-7ka")))
                (list t '(#x62 #x6C #x6F #xDF)))
         (equal (mv-list 2 (punycode-encode '(#xFC)))
                (list t (acl2::string=>nats "tda")))
         (equal (mv-list 2 (punycode-decode (acl2::string=>nats "tda")))
                (list t '(#xFC)))
         (equal (mv-list 2 (punycode-encode '(#x75 #x308)))
                (list t (acl2::string=>nats "u-ccb")))
         (equal (mv-list 2 (punycode-decode (acl2::string=>nats "u-ccb")))
                (list t '(#x75 #x308)))
         (equal (mv-list 2 (punycode-encode '(#x61 #x2488)))
                (list t (acl2::string=>nats "a-ecp")))
         (equal (mv-list 2 (punycode-decode (acl2::string=>nats "a-ecp")))
                (list t '(#x61 #x2488)))
         (equal (mv-list 2 (punycode-decode (acl2::string=>nats "0")))
                (list nil nil))
         (equal (mv-list 2 (punycode-encode '(#x61 #xD900 #x7A)))
                (list nil nil)))
    :rule-classes nil))
