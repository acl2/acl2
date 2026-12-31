struct point {
  int x;
  int z;
};

static struct point p;

int first_ptr(int n, ...);

int main(void) {
  return first_ptr(1, &p);
}
