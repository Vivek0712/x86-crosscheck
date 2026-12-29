/* Turns one planted error on, for one thread, while one call runs, and counts how often it acted.
   planted_is(n) is asked in the changed copies of the models, only at places where the error would change a value. */
#include <lean/lean.h>
static _Thread_local uint32_t current, hits;
LEAN_EXPORT uint8_t xcheck_planted(uint32_t n) {
  if (n == current && n) { hits++; return 1; }
  return 0;
}
/* withPlanted (n) (f : Unit -> a) : a x UInt32 */
LEAN_EXPORT lean_object *xcheck_with_planted(uint32_t n, lean_object *f) {
  uint32_t before = current, before_hits = hits;
  current = n; hits = 0;
  lean_object *a = lean_apply_1(f, lean_box(0));
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, a);
  lean_ctor_set(pair, 1, lean_box_uint32(hits));
  current = before; hits = before_hits;
  return pair;
}
