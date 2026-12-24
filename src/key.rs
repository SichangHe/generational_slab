//! A key and its two halves.

use vstd::prelude::*;

verus! {

/// The number of the slot of a key.
pub open spec fn slot_of(key: u64) -> nat {
  (key % 0x1_0000_0000) as nat
}

pub(crate) open spec fn generation_of(key: u64) -> nat {
  (key / 0x1_0000_0000) as nat
}

pub(crate) fn new_key(generation: u32, slot: u32) -> (key: u64)
  ensures
    slot_of(key) == slot,
    generation_of(key) == generation,
{
  let (g, s) = (generation as u64, slot as u64);
  assert(g << 32 | s == g * 0x1_0000_0000 + s) by (bit_vector)
    requires
      g < 0x1_0000_0000,
      s < 0x1_0000_0000,
  ;
  g << 32 | s
}

/// The generation and the slot.
pub(crate) fn split(key: u64) -> (r: (u32, usize))
  ensures
    r.0 == generation_of(key),
    r.1 == slot_of(key),
{
  assert(key >> 32 == key / 0x1_0000_0000 && key >> 32 < 0x1_0000_0000) by (bit_vector);
  assert(key as u32 == key % 0x1_0000_0000) by (bit_vector);
  ((key >> 32) as u32, key as u32 as usize)
}

/// What it says: a key is fixed by its halves.
pub(crate) proof fn same_halves(a: u64, b: u64)
  requires
    slot_of(a) == slot_of(b),
    generation_of(a) == generation_of(b),
  ensures
    a == b,
{
}

}
