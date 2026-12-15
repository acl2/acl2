; C Library
;
; Copyright (C) 2025 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Grant Jurgensen (grant@kestrel.edu)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "C2C")

(include-book "std/testing/must-fail" :dir :system)
(include-book "std/testing/must-succeed-star" :dir :system)

(include-book "../../../syntax/input-files")
(include-book "../../../syntax/output-files")

(include-book "../../constant-propagation")
(include-book "../utilities")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test1.c")
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test1.c"
    :content "int foo(void) {
  int x = 0;
  x = 8;
  unsigned int y = -8;
  return 0;
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test2.c")
                   :process :parse
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test2.c"
    :content "int foo(int y) {
  int x = 42;
  {
    baz();
  }
  return 0;
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test3.c")
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test3.c"
    :content "int foo(int y) {
  int x;
  if (y) {
    x = 0;
  } else {
    x = 0;
  }
  return 0;
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; An assignment of an unknown value makes the variable unknown.

(acl2::must-succeed*
  (c$::input-files :files '("test4.c")
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test4.c"
    :content "int foo(int y) {
  int x = 1;
  x = y;
  int z = 1;
  z += y;
  return x + z;
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Values from before a loop are not used inside the loop.

(acl2::must-succeed*
  (c$::input-files :files '("test5.c")
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test5.c"
    :content "int foo(void) {
  int i = 0;
  while (i < 3) {
    i++;
  }
  return i;
}

int bar(void) {
  int n = 0;
  for (int j = 0; j < 3; j++) {
    n = n + 1;
  }
  return n;
}

int baz(void) {
  int k = 0;
  do {
    k = k + 1;
  } while (k < 3);
  return k;
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A variable with different values on the two paths of an if is unknown
;; afterwards, even when it shadows a variable with a known value.

(acl2::must-succeed*
  (c$::input-files :files '("test6.c")
                   :const *old*)

  (defconst *new*
    (const-prop-code-ensemble *old*))

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test6.c"
    :content "int foo(int c) {
  int x = 1;
  {
    int x = 2;
    if (c) {
      x = 3;
    }
    return x;
  }
}
")

  :with-output-off nil)
