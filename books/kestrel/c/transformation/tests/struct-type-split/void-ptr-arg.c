struct point {
  int x;
  int z;
};

static struct point p;

int first_int(void *obj, ...);

int main(void) {
  return first_int(&p, 42);
}
