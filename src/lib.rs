//! A map that hands out its own keys.
//!
//! A key is one `u64`: the upper 32 bits are a generation, the lower 32 bits the number of a slot. The slot is found by its number, then
//! the generations are compared. Each use of a slot has the next generation. So a key of a removed value finds nothing, also when its slot is
//! in use again. Only after 2^32 - 1 more uses does a slot hand out the same key again.
//!
//! Proven with Verus: each function keeps its promise (`ensures`) if its caller keeps to `requires`, and that is only that the slab came from
//! `new`. Trusted are Verus, the compiler, and what `vstd` says of `Vec`, `VecDeque` and `Option`.
#![cfg_attr(doctest, doc = include_str!("../README.md"))]

mod key;
mod proof;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
pub use key::slot_of;
use key::*;
use std::collections::VecDeque;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use proof::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::vecdeque::VecDequeAdditionalSpecFns;

verus! {

/// Generations go from 1 to this, then begin at 1 again. So no key is 0.
pub spec const N_GENERATIONS: nat = 0xffff_ffff;

/// Slots are numbered with 32 bits, so there are at most so many.
pub spec const MAX_SLOTS: nat = 0x1_0000_0000;

struct Slot<T> {
  /// That of the last key handed out for this slot.
  generation: u32,
  value: Option<T>,
}

pub struct GenerationalSlab<T> {
  slots: Vec<Slot<T>>,
  /// The numbers of the slots to use again. The one that is free for longest comes first, so that generations grow slowly.
  /// Nobody may rely on this order: it is tested, not proven.
  free: VecDeque<u32>,
  /// How often each slot was used.
  #[allow(dead_code)]
  n_uses: Ghost<Seq<nat>>,
}

// === What the promises speak of ===

impl<T> View for GenerationalSlab<T> {
  type V = Map<u64, T>;

  /// The values that are here, by their keys.
  closed spec fn view(&self) -> Map<u64, T> {
    Map::new(all_keys().filter(|key: u64| self.finds(key)), |key: u64| self.slots[slot_of(key) as int].value->0)
  }
}

impl<T> GenerationalSlab<T> {
  /// The slots in memory. Each is in use or free.
  pub closed spec fn n_slots(&self) -> nat {
    self.slots.len() as nat
  }

  /// How often a slot was used, that is, how many keys it handed out.
  pub closed spec fn n_uses(&self, slot: nat) -> nat {
    if slot < self.n_uses@.len() { self.n_uses@[slot as int] } else { 0 }
  }

  /// Holds from `new` on. No caller can break it.
  pub closed spec fn is_ok(&self) -> bool {
    &&& self.n_slots() == self@.len() + self.free.len() <= MAX_SLOTS
    &&& self.n_uses@.len() == self.n_slots()
    &&& forall |i: int| 0 <= i < self.slots.len() ==> self.slot_is_ok(i)
    &&& forall |j: int| 0 <= j < self.free.len() ==> (#[trigger] self.free[j]) < self.slots.len()
    &&& self.free@.no_duplicates()
  }

  // === The functions ===

  pub fn new() -> (r: Self)
    ensures
      r.is_ok(),
      r@ == Map::<u64, T>::empty(),
      r.n_slots() == 0,
      forall |slot: nat| r.n_uses(slot) == 0,
  {
    let r = GenerationalSlab { slots: Vec::new(), free: VecDeque::new(), n_uses: Ghost(Seq::empty()) };
    proof {
      r.what_is_here();
      assert(r@ =~= Map::empty());
    }
    r
  }

  /// How many values are here.
  pub fn len(&self) -> (n: usize)
    requires
      self.is_ok(),
    ensures
      n == self@.len(),
  {
    self.slots.len() - self.free.len()
  }

  pub fn is_empty(&self) -> (r: bool)
    requires
      self.is_ok(),
    ensures
      r == (self@.len() == 0),
  {
    self.len() == 0
  }

  /// Puts the value in and returns its key, which no other value here has. If there are 2^32 values already, it gives the value back, and
  /// nothing changes.
  pub fn insert(&mut self, value: T) -> (r: Result<u64, T>)
    requires
      old(self).is_ok(),
    ensures
      final(self).is_ok(),
      r is Err <==> old(self)@.len() == MAX_SLOTS,
      match r {
        Ok(key) => {
          let slot = slot_of(key);
          &&& !old(self)@.contains_key(key) && key != 0
          &&& final(self)@ == old(self)@.insert(key, value)
          // There is a new slot only if all are in use. So there are as many as the most values that were ever here at the same time.
          &&& final(self).n_slots() == if final(self)@.len() > old(self).n_slots() { final(self)@.len() } else { old(self).n_slots() }
          // See `a_key_comes_back_late`.
          &&& key == nth_key(slot, old(self).n_uses(slot))
          &&& forall |i: nat| #[trigger] final(self).n_uses(i) == old(self).n_uses(i) + if i == slot { 1nat } else { 0 }
        },
        Err(same) => same == value && final(self)@ == old(self)@ && final(self).same_slots(old(self)),
      },
  {
    let ghost before = *self;
    if let Some(i) = self.free.pop_front() {
      proof { before.the_first_is_free(i); }
      let slot = &mut self.slots[i as usize];
      slot.generation = if slot.generation == u32::MAX { 1 } else { slot.generation + 1 };
      slot.value = Some(value);
      let key = new_key(slot.generation, i);
      proof {
        self.n_uses@ = self.n_uses@.update(i as int, self.n_uses@[i as int] + 1);
        after_reuse(before, *self, key, value);
      }
      Ok(key)
    } else if (self.slots.len() as u64) < 0x1_0000_0000 {
      let key = new_key(1, self.slots.len() as u32);
      self.slots.push(Slot { generation: 1, value: Some(value) });
      proof {
        self.n_uses@ = self.n_uses@.push(1);
        after_a_new_slot(before, *self, key, value);
      }
      Ok(key)
    } else {
      proof { after_change(before, *self, 0); }
      Err(value)
    }
  }

  pub fn get(&self, key: u64) -> (r: Option<&T>)
    requires
      self.is_ok(),
    ensures
      match r {
        Some(value) => self@.contains_key(key) && *value == self@[key],
        None => !self@.contains_key(key),
      },
  {
    proof { self.what_is_here(); }
    let (generation, i) = split(key);
    if i < self.slots.len() && self.slots[i].generation == generation { self.slots[i].value.as_ref() } else { None }
  }

  /// The caller may change the value. Nothing else changes.
  pub fn get_mut(&mut self, key: u64) -> (r: Option<&mut T>)
    requires
      old(self).is_ok(),
    ensures
      final(self).is_ok(),
      final(self).same_slots(old(self)),
      match r {
        Some(value) => {
          &&& old(self)@.contains_key(key) && *value == old(self)@[key]
          &&& final(self)@ == old(self)@.insert(key, *final(value))
        },
        None => !old(self)@.contains_key(key) && final(self)@ == old(self)@,
      },
  {
    proof { after_change(*self, *final(self), key); }
    let (generation, i) = split(key);
    if i < self.slots.len() && self.slots[i].generation == generation { self.slots[i].value.as_mut() } else { None }
  }

  /// Takes the value out. Its slot is free from then on.
  pub fn remove(&mut self, key: u64) -> (r: Option<T>)
    requires
      old(self).is_ok(),
    ensures
      final(self).is_ok(),
      final(self).same_slots(old(self)),
      final(self)@ == old(self)@.remove(key),
      match r {
        Some(value) => old(self)@.contains_key(key) && value == old(self)@[key],
        None => !old(self)@.contains_key(key),
      },
  {
    let ghost before = *self;
    proof { self.what_is_here(); }
    let (generation, i) = split(key);
    if i >= self.slots.len() || self.slots[i].generation != generation {
      assert(self@.remove(key) =~= self@);
      return None;
    }
    let slot = &mut self.slots[i];
    match slot.value.take() {
      None => {
        proof { after_change(before, *self, key); }
        assert(self@.remove(key) =~= self@);
        None
      },
      Some(value) => {
        self.free.push_back(i as u32);
        proof { after_remove(before, *self, key); }
        Some(value)
      },
    }
  }

  /// Takes all values out. The generations stay, so the old keys find nothing afterwards.
  pub fn drain(&mut self) -> (values: Vec<T>)
    requires
      old(self).is_ok(),
    ensures
      final(self).is_ok(),
      final(self).same_slots(old(self)),
      final(self)@ == Map::<u64, T>::empty(),
      each_once(values@, old(self)@),
  {
    let ghost before = *self;
    let ghost mut keys = Seq::<u64>::empty();
    let mut values = Vec::with_capacity(self.len());
    proof { self.what_is_here(); }
    let n = self.slots.len();
    for i in 0..n
      invariant
        self.is_ok(),
        self.same_slots(&before),
        self.slots.len() == before.slots.len() == n <= MAX_SLOTS,
        self@ <= before@,
        // The values of the first i slots are taken out, in this order.
        forall |key: u64| #[trigger] self@.contains_key(key) <==> before@.contains_key(key) && slot_of(key) >= i,
        forall |key: u64| #[trigger] keys.contains(key) <==> before@.contains_key(key) && slot_of(key) < i,
        keys.no_duplicates(),
        values@ =~= keys.map_values(|key: u64| before@[key]),
    {
      let key = new_key(self.slots[i].generation, i as u32);
      proof {
        self.what_is_here();
        assert forall |k: u64| #[trigger] before@.contains_key(k) && slot_of(k) == i implies k == key && self@.contains_key(k) by {
          assert(self@.contains_key(k));
          same_halves(k, key);
        }
      }
      if let Some(value) = self.remove(key) {
        values.push(value);
        proof {
          assert(!keys.contains(key));
          assert forall |k: u64| #[trigger] keys.push(key).contains(k) <==> keys.contains(k) || k == key by {
            assert(keys.push(key)[keys.len() as int] == key);
            if keys.contains(k) { assert(keys.push(key)[keys.index_of(k)] == k); }
          }
          keys = keys.push(key);
        }
      }
    }
    proof {
      self.what_is_here();
      before.what_is_here();
      assert(self@ =~= Map::empty());
      assert(keys.to_set() =~= before@.dom());
    }
    values
  }

  /// No slot was used, and there are as many as before.
  pub open spec fn same_slots(&self, before: &Self) -> bool {
    self.n_slots() == before.n_slots() && forall |slot: nat| #[trigger] self.n_uses(slot) == before.n_uses(slot)
  }
}

/// The list has the value of each key once, and nothing else.
pub open spec fn each_once<T>(values: Seq<T>, map: Map<u64, T>) -> bool {
  exists |keys: Seq<u64>| #![trigger keys.no_duplicates()]
    keys.no_duplicates() && keys.to_set() == map.dom() && values == keys.map_values(|key: u64| map[key])
}

/// The key that a slot hands out when it was used n times before.
pub open spec fn nth_key(slot: nat, n: nat) -> u64 {
  ((n % N_GENERATIONS + 1) * 0x1_0000_0000 + slot) as u64
}

/// What it says: if a slot hands out the same key a second time, it was used 2^32 - 1 times since. So a key of a removed value finds nothing
/// until then.
pub proof fn a_key_comes_back_late(slot: nat, m: nat, n: nat)
  requires
    slot < MAX_SLOTS,
    m < n,
    nth_key(slot, m) == nth_key(slot, n),
  ensures
    n >= m + N_GENERATIONS,
{
  assert(m % N_GENERATIONS == n % N_GENERATIONS);
  assert(n >= m + N_GENERATIONS) by (nonlinear_arith)
    requires m % 0xffff_ffff == n % 0xffff_ffff, m < n, N_GENERATIONS == 0xffff_ffff;
}

impl<T> Default for GenerationalSlab<T> {
  fn default() -> (r: Self)
    ensures
      r.is_ok(),
      r@ == Map::<u64, T>::empty(),
  {
    Self::new()
  }
}

}
