int foo(void) {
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
