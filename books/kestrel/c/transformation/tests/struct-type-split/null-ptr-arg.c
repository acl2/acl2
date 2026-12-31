struct point {
  int x;
  int z;
};

int getx(struct point *q, ...);

int main(void) {
  void *r = 0;
  return getx(0, r);
}
