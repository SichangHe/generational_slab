use super::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vecdeque::VecDequeAdditionalSpecFns;

verus! {

pub(crate) open spec fn all_keys() -> Set<u64> {
  Set::range_inclusive(0, u64::MAX)
}

impl<T> GenerationalSlab<T> {
  /// The value of this key is here.
  pub(crate) open spec fn finds(&self, key: u64) -> bool {
    let i = slot_of(key) as int;
    i < self.slots.len() && self.slots[i].generation == generation_of(key) && self.slots[i].value is Some
  }

  pub(crate) open spec fn slot_is_ok(&self, i: int) -> bool {
    &&& self.slots[i].value is None <==> self.free@.contains(i as u32)
    &&& self.n_uses@[i] >= 1 && self.slots[i].generation == (self.n_uses@[i] - 1) % (N_GENERATIONS as int) + 1
  }

  /// The view, key by key.
  pub(crate) proof fn what_is_here(&self)
    ensures
      forall |key: u64| #[trigger] self@.contains_key(key) <==> self.finds(key),
      forall |key: u64| #[trigger] self@.contains_key(key) ==> self@[key] == self.slots[slot_of(key) as int].value->0,
  {
  }

  pub(crate) proof fn the_first_is_free(&self, i: u32)
    requires
      self.is_ok(),
      self.free.len() > 0,
      self.free[0] == i,
    ensures
      i < self.slots.len(),
      self.slots[i as int].value is None,
  {
    assert(self.free@.contains(i));
    assert(self.slot_is_ok(i as int));
  }
}

/// What it says: `insert` keeps its promises when it uses a free slot. Why: only this slot changes, and it had no value.
pub(crate) proof fn after_reuse<T>(a: GenerationalSlab<T>, b: GenerationalSlab<T>, key: u64, value: T)
  requires
    a.is_ok(),
    a.free.len() > 0,
    ({
      let i = a.free[0] as int;
      &&& slot_of(key) == i && generation_of(key) == b.slots[i].generation
      &&& b.slots[i].generation == if a.slots[i].generation == u32::MAX { 1 } else { a.slots[i].generation + 1 }
      &&& b.slots[i].value == Some(value)
      &&& b.slots@ =~= a.slots@.update(i, b.slots[i])
      &&& b.n_uses@ =~= a.n_uses@.update(i, a.n_uses@[i] + 1)
    }),
    b.free@ == a.free@[1..],
  ensures
    b.is_ok(),
    !a@.contains_key(key),
    b@ == a@.insert(key, value),
    key == nth_key(slot_of(key), a.n_uses(slot_of(key))),
    b.n_slots() == a.n_slots() >= b@.len(),
{
  let i = a.free[0] as int;
  a.the_first_is_free(a.free[0]);
  a.what_is_here();
  b.what_is_here();
  assert(a.slot_is_ok(i));
  assert forall |k: u64| #[trigger] b@.contains_key(k) <==> a@.insert(key, value).contains_key(k) by {
    if slot_of(k) == i && b.finds(k) { same_halves(k, key); }
  }
  assert(b@ =~= a@.insert(key, value));
  next_generation(a.n_uses@[i]);
  assert forall |j: int| 0 <= j < b.slots.len() implies b.slot_is_ok(j) by {
    assert(a.slot_is_ok(j));
    if b.free@.contains(j as u32) {
      let k = choose |k: int| 0 <= k < b.free.len() && b.free@[k] == j as u32;
      assert(a.free@[k + 1] == j as u32);
    }
    if a.free@.contains(j as u32) && j != i {
      let k = choose |k: int| 0 <= k < a.free.len() && a.free@[k] == j as u32;
      assert(b.free@[k - 1] == j as u32);
    }
  }
}

/// What it says: the generation after n uses, and the next one. Why: the remainder grows by one, or begins at 0 again.
proof fn next_generation(n: nat)
  requires
    n >= 1,
  ensures
    ({
      let g = (n - 1) % (N_GENERATIONS as int) + 1;
      n % N_GENERATIONS + 1 == if g == 0xffff_ffff { 1 } else { g + 1 }
    }),
{
}

/// What it says: `insert` keeps its promises when it adds a slot. Why: the other slots do not change.
pub(crate) proof fn after_a_new_slot<T>(a: GenerationalSlab<T>, b: GenerationalSlab<T>, key: u64, value: T)
  requires
    a.is_ok(),
    a.free.len() == 0,
    a.slots.len() < MAX_SLOTS,
    slot_of(key) == a.slots.len() && generation_of(key) == 1,
    b.slots@ =~= a.slots@.push(Slot { generation: 1, value: Some(value) }),
    b.n_uses@ =~= a.n_uses@.push(1),
    b.free@ == a.free@,
  ensures
    b.is_ok(),
    !a@.contains_key(key),
    b@ == a@.insert(key, value),
    key == nth_key(slot_of(key), 0),
    b.n_slots() == a.n_slots() + 1 == b@.len(),
{
  a.what_is_here();
  b.what_is_here();
  assert forall |k: u64| #[trigger] b@.contains_key(k) <==> a@.insert(key, value).contains_key(k) by {
    if slot_of(k) == slot_of(key) && b.finds(k) { same_halves(k, key); }
  }
  assert(b@ =~= a@.insert(key, value));
  assert forall |j: int| 0 <= j < b.slots.len() implies b.slot_is_ok(j) by {
    if j < a.slots.len() { assert(a.slot_is_ok(j)); }
  }
}

/// What it says: `get_mut` keeps its promises. Why: only the value under this key may change, and a value stays there.
pub(crate) proof fn after_change<T>(a: GenerationalSlab<T>, b: GenerationalSlab<T>, key: u64)
  requires
    a.is_ok(),
  ensures
    a@.contains_key(key) <==> a.finds(key),
    a.finds(key) ==> a@[key] == a.slots[slot_of(key) as int].value->0,
    b.slots@ =~= a.slots@ && b.free@ =~= a.free@ && b.n_uses == a.n_uses ==> b.is_ok() && b@ == a@,
    ({
      let i = slot_of(key) as int;
      &&& a.finds(key)
      &&& b.slots@ =~= a.slots@.update(i, b.slots[i])
      &&& b.slots[i].generation == a.slots[i].generation && b.slots[i].value is Some
      &&& b.free@ =~= a.free@ && b.n_uses == a.n_uses
    }) ==> b.is_ok() && b@ == a@.insert(key, b.slots[slot_of(key) as int].value->0),
{
  let i = slot_of(key) as int;
  a.what_is_here();
  b.what_is_here();
  if b.slots@ =~= a.slots@ && b.free@ =~= a.free@ && b.n_uses == a.n_uses {
    assert(b@ =~= a@);
    assert forall |j: int| 0 <= j < b.slots.len() implies b.slot_is_ok(j) by { assert(a.slot_is_ok(j)); }
  }
  if a.finds(key) && b.slots@ =~= a.slots@.update(i, b.slots[i]) && b.slots[i].generation == a.slots[i].generation
    && b.slots[i].value is Some && b.free@ =~= a.free@ && b.n_uses == a.n_uses {
    assert forall |k: u64| #[trigger] b@.contains_key(k) <==> a@.contains_key(k) by {}
    assert forall |k: u64| slot_of(k) == i && #[trigger] b.finds(k) implies k == key by { same_halves(k, key); }
    assert(b@ =~= a@.insert(key, b.slots[i].value->0));
    assert forall |j: int| 0 <= j < b.slots.len() implies b.slot_is_ok(j) by { assert(a.slot_is_ok(j)); }
  }
}

/// What it says: `remove` keeps its promises. Why: only this slot changes. It had a value, so it was not among the free ones.
pub(crate) proof fn after_remove<T>(a: GenerationalSlab<T>, b: GenerationalSlab<T>, key: u64)
  requires
    a.is_ok(),
    a.finds(key),
    ({
      let i = slot_of(key) as int;
      &&& b.slots@ =~= a.slots@.update(i, Slot { value: None, ..a.slots[i] })
      &&& b.free@ == a.free@.push(i as u32)
    }),
    b.n_uses@ =~= a.n_uses@,
  ensures
    b.is_ok(),
    a@.contains_key(key),
    b@ == a@.remove(key),
{
  let i = slot_of(key) as int;
  a.what_is_here();
  b.what_is_here();
  assert forall |k: u64| #[trigger] b@.contains_key(k) <==> a@.remove(key).contains_key(k) by {
    if slot_of(k) == i && a.finds(k) { same_halves(k, key); }
  }
  assert(b@ =~= a@.remove(key));
  assert(a.slot_is_ok(i));
  assert(!a.free@.contains(i as u32));
  assert forall |j: int| 0 <= j < b.slots.len() implies b.slot_is_ok(j) by {
    assert(a.slot_is_ok(j));
    if a.free@.contains(j as u32) {
      let k = choose |k: int| 0 <= k < a.free.len() && a.free@[k] == j as u32;
      assert(b.free@[k] == j as u32);
    }
    assert(b.free@[a.free.len() as int] == i as u32);
  }
}

}
