int foo(int y) {
  int x = 1;
  x = y;
  int z = 1;
  z += y;
  return x + z;
}
