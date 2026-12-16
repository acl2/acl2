int foo(int c) {
  int x = 1;
  {
    int x = 2;
    if (c) {
      x = 3;
    }
    return x;
  }
}
