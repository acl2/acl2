int vsum(int n, __builtin_va_list ap) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    s += __builtin_va_arg(ap, int);
  }
  return s;
}
