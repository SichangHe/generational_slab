//! What needs a look inside, or is not promised.

use super::*;

fn halves(key: u64) -> (u64, u64) {
  (key >> 32, key & 0xffff_ffff)
}

#[test]
fn the_oldest_free_slot_comes_first() {
  let mut slab = GenerationalSlab::new();
  let keys: Vec<u64> = (0..4).map(|i| slab.insert(i).unwrap()).collect();
  [2, 0, 3].iter().for_each(|i| assert!(slab.remove(keys[*i]).is_some()));
  let again: Vec<_> = (0..4).map(|i| halves(slab.insert(i).unwrap())).collect();
  assert_eq!(again, [(2, 2), (2, 0), (2, 3), (1, 4)]);
  assert_eq!(slab.slots.len(), 5);
}

#[test]
fn after_the_highest_generation_comes_1() {
  let mut slab = GenerationalSlab::new();
  let first = slab.insert("a").unwrap();
  slab.remove(first);
  slab.slots[0].generation = u32::MAX - 1;
  let highest = slab.insert("b").unwrap();
  assert_eq!(halves(highest), (0xffff_ffff, 0));
  assert_eq!(slab.get(first), None);
  assert_eq!(slab.remove(highest), Some("b"));
  assert_eq!(slab.insert("c"), Ok(first));
  assert_eq!((slab.get(highest), slab.get(first), slab.slots.len()), (None, Some(&"c"), 1));
}
