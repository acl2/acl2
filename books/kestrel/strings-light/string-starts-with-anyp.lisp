; Checking whether a string starts with any of a list of prefixes
;
; Copyright (C) 2022-2026 Kestrel Institute
;
; License: A 3-clause BSD license. See the file books/3BSD-mod.txt.
;
; Author: Eric Smith (eric.smith@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "string-starts-withp")

(defun string-starts-with-anyp (string prefixes)
  (declare (xargs :guard (and (stringp string)
                              (string-listp prefixes))))
  (if (endp prefixes)
      nil
    (or (string-starts-withp string (first prefixes))
        (string-starts-with-anyp string (rest prefixes)))))
