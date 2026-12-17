long first(long arr[]) {
  long **p = &arr;
  return (*p)[0] + arr[1];
}
