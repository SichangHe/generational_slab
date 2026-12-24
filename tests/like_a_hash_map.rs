//! The slab against a `HashMap` that is told the same.

use generational_slab::GenerationalSlab;
use std::collections::HashMap;

/// Xorshift, so that a failure comes again.
struct Random(u64);

impl Random {
  fn below(&mut self, n: usize) -> usize {
    self.0 ^= self.0 << 13;
    self.0 ^= self.0 >> 7;
    self.0 ^= self.0 << 17;
    (self.0 % n as u64) as usize
  }
}

/// `n_inserts` of 100 steps insert, so it says how full the slab gets.
fn compare(seed: u64, n_inserts: usize) {
  let mut random = Random(seed);
  let mut slab = GenerationalSlab::new();
  let mut map = HashMap::new();
  // Those of removed values too.
  let mut keys = Vec::new();
  for step in 0..20_000 {
    let key = if keys.is_empty() { 0 } else { keys[random.below(keys.len())] };
    match random.below(100) {
      n if n < n_inserts => {
        let value = format!("value {step}");
        let key = slab.insert(value.clone()).unwrap();
        assert!(key != 0 && !keys.contains(&key), "{key:#x} was handed out before");
        map.insert(key, value);
        keys.push(key);
      }
      n if n < n_inserts + 40 => assert_eq!(slab.remove(key), map.remove(&key)),
      n if n < n_inserts + 50 => {
        let (a, b) = (slab.get_mut(key), map.get_mut(&key));
        assert_eq!(a, b);
        a.into_iter().chain(b).for_each(|value| value.push('!'));
      }
      _ => {
        // Also keys that nobody handed out.
        let made_up = key ^ 1 << random.below(64);
        assert_eq!((slab.get(key), slab.get(made_up)), (map.get(&key), map.get(&made_up)));
      }
    }
    assert_eq!((slab.len(), slab.is_empty()), (map.len(), map.is_empty()));
  }
  assert!(keys.iter().all(|key| slab.get(*key) == map.get(key)));
  let (mut values, mut expected) = (slab.drain(), map.into_values().collect::<Vec<_>>());
  values.sort();
  expected.sort();
  assert_eq!(values, expected);
  assert!(slab.is_empty() && keys.iter().all(|key| slab.get(*key).is_none()));
  assert!(!keys.contains(&slab.insert(String::new()).unwrap()));
}

#[test]
fn few_values() {
  (1..=4).for_each(|seed| compare(seed, 10));
}

#[test]
fn many_values() {
  (5..=8).for_each(|seed| compare(seed, 48));
}

#[test]
fn drops_each_value_once() {
  let value = std::rc::Rc::new(());
  let mut slab = GenerationalSlab::default();
  let keys: Vec<u64> = (0..10).map(|_| slab.insert(value.clone()).unwrap()).collect();
  keys[..5].iter().for_each(|key| drop(slab.remove(*key)));
  assert_eq!(std::rc::Rc::strong_count(&value), 6);
  slab.insert(value.clone()).unwrap();
  drop(slab);
  assert_eq!(std::rc::Rc::strong_count(&value), 1);
}
