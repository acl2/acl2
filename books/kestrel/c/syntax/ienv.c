#include <limits.h>
#include <stdio.h>

int main(void) {
  #ifdef __STDC_VERSION__
    long stdc = __STDC_VERSION__;
  #else
    long stdc = 0;
  #endif

  // Note: Clang also defines __GNUC__
  #if defined(__GNUC__) && !defined(__clang__) && !defined(__STRICT_ANSI__)
    _Bool gcc_extensions = 1;
  #else
    _Bool gcc_extensions = 0;
  #endif

  #if defined(__clang__) && !defined(__STRICT_ANSI__)
    _Bool clang_extensions = 1;
  #else
    _Bool clang_extensions = 0;
  #endif

  // See [CHERI:Table 4.3].
  // Morello CHERI Clang defines __CHERI__ only in purecap mode;
  // __has_feature(capabilities) also holds in hybrid mode.
  _Bool cheri_extensions = 0;
  #if defined(__CHERI__) || defined(_MIPS_ARCH_CHERI)
    cheri_extensions = 1;
  #endif
  #if defined(__has_feature)
    #if __has_feature(capabilities)
      cheri_extensions = 1;
    #endif
  #endif

  printf("%ld\n", stdc);                 // version -> c standard
  printf("%d\n", gcc_extensions);        // version -> gcc extensions
  printf("%d\n", clang_extensions);      // version -> clang extensions
  printf("%d\n", cheri_extensions);      // version -> cheri extensions
  printf("%zu\n", sizeof(_Bool));        // bool-bytes
  printf("%zu\n", sizeof(short));        // short-bytes
  printf("%zu\n", sizeof(int));          // int-bytes
  printf("%zu\n", sizeof(long));         // long-bytes
  printf("%zu\n", sizeof(long long));    // llong-bytes
  printf("%zu\n", sizeof(float));        // float-bytes
  printf("%zu\n", sizeof(double));       // double-bytes
  printf("%zu\n", sizeof(long double));  // ldouble-bytes
  printf("%zu\n", sizeof(void *));       // pointer-bytes
  // See [C17:5.2.4.2.1/2]
  printf("%d\n", CHAR_MIN < 0);          // plain-char-signedp

  return 0;
}
