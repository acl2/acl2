struct point {
  int x;
  int z;
};

int main(void) {
  struct point a = {.x = 40, .z = 2};
  void *r = 0;
  struct point *p = r ? (void *) 0 : &a;
  return p->x + p->z;
}
