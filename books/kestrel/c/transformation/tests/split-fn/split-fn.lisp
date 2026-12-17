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

(include-book "../../split-fn")
(include-book "../utilities")


(defconst *ienv-gcc*
  (c$::ienv-default :dialect (c::make-dialect :std (c::standard-c17)
                                              :gcc t)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test1.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "foo"
            :new-fn "bar"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test1.c"
    :content "int bar(int *x, int *y) {
  return (*x) + (*y);
}

int foo(int y) {
  int x = 5;
  return bar(&x, &y);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test2.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "add_and_sub_all"
            :new-fn "sub_all"
            :split-point 2)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test2.c"
    :content "unsigned long sub_all(long arr[], unsigned int *len, long *total) {
  for (unsigned int i = 0; i < (*len); i++) {
    (*total) -= arr[i];
  }
  return (unsigned long) (*total);
}

unsigned long add_and_sub_all(long arr[], unsigned int len) {
  long total = 0l;
  for (unsigned int i = 0; i < len; i++) {
    total += arr[i];
  }
  return sub_all(arr, &len, &total);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test3.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "foo"
            :new-fn "baz"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test3.c"
    :content "int bar(int);

int w = 42;

int baz(int *x, long *y, long *z) {
  (*y) = bar((*x));
  return (*x) + (*y) + (*z);
}

int foo(int x) {
  long y = 0, z = 5;
  return baz(&x, &y, &z);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test4.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "foo"
            :new-fn "baz"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test4.c"
    :content "int bar(void);

int baz(int (* const (*arr)[])(void)) {
  int ret = (*arr)[0]();
  return ret;
}

int foo(int x) {
  int (* const arr[])(void) = {bar};
  return baz(&arr);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("test5.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "foo"
            :new-fn "bar"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test5.c"
    :content "int bar(int *x) {
  int y = 0;
  return (*x) + y;
}

int foo() {
  int x = 5;
  return bar(&x);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(acl2::must-succeed*
  (c$::input-files :files '("alias.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "main"
            :new-fn "main_0"
            :split-point 2)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/alias.c"
    :content "int main_0(int *x, int **y) {
  (*x)++;
  return *(*y);
}

int main(void) {
  int x = 0;
  int *y = &x;
  return main_0(&x, &y);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Parameters of array or function type are passed by value.

(acl2::must-succeed*
  (c$::input-files :files '("test6.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "apply"
            :new-fn "apply_0"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test6.c"
    :content "int apply_0(int f(int), int *y) {
  return f((*y));
}

int apply(int f(int), int x) {
  int y = x + 1;
  return apply_0(f, &y);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; So are parameters of unknown type, such as va_list.

(acl2::must-succeed*
  (c$::input-files :files '("test9.c")
                   :const *old*
                   :ienv *ienv-gcc*)

  (split-fn *old*
            *new*
            :target "vsum"
            :new-fn "vsum_0"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test9.c"
    :content "int vsum_0(__builtin_va_list ap, int *n, int *s) {
  for (int i = 0; i < (*n); i++) {
    (*s) += __builtin_va_arg(ap, int);
  }
  return (*s);
}

int vsum(int n, __builtin_va_list ap) {
  int s = 0;
  return vsum_0(ap, &n, &s);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Such a parameter may not have its address taken before the split point.

(acl2::must-succeed*
  (c$::input-files :files '("test7.c")
                   :const *old*)

  (acl2::must-fail
    (split-fn *old*
              *new*
              :target "first"
              :new-fn "first_0"
              :split-point 1))

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; It may after the split point.

(acl2::must-succeed*
  (c$::input-files :files '("test8.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "last"
            :new-fn "last_0"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test8.c"
    :content "long get(long **p);

long last_0(long arr[], long *x) {
  return get(&arr) + arr[(*x)];
}

long last(long arr[], long n) {
  long x = n - 1;
  return last_0(arr, &x);
}
")

  :with-output-off nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; A void function ends with a call of the new function, not a return of it.

(acl2::must-succeed*
  (c$::input-files :files '("test10.c")
                   :const *old*)

  (split-fn *old*
            *new*
            :target "show"
            :new-fn "show_0"
            :split-point 1)

  (c$::output-files :const *new*
                    :base-dir "new")

  (assert-file-contents
    :file "new/test10.c"
    :content "void print(int);

void show_0(int *i, int *n) {
  while ((*i) < (*n)) {
    print((*i));
    (*i)++;
  }
}

void show(int n) {
  int i = 0;
  show_0(&i, &n);
}
")

  :with-output-off nil)
