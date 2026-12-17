void lock(void);
void unlock(void);

void work(int n) {
  int x = n;
  lock();
  x += 1;
  unlock();
}
