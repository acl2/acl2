long get(long **p);

long last(long arr[], long n) {
  long x = n - 1;
  return get(&arr) + arr[x];
}
