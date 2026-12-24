# `generational_slab`

(authored by agents)

A map that hands out its own keys, proven with [Verus](https://github.com/verus-lang/verus).

```rust
use generational_slab::GenerationalSlab;

let mut slab = GenerationalSlab::new();
let key = slab.insert("hello").unwrap();
assert_eq!(slab.get(key), Some(&"hello"));
assert_eq!(slab.remove(key), Some("hello"));
// Its slot is used again, but the old key finds nothing.
let new_key = slab.insert("world").unwrap();
assert_eq!((slab.get(key), slab.get(new_key)), (None, Some(&"world")));
```

A key is one `u64`, so it can go where only a number can, such as to the OS with a socket. It is never 0.

- The upper 32 bits are a generation, the lower 32 bits the number of a slot in a vector. A lookup reads the slot and compares generations.
- A free slot is used again with the next generation. The one that is free for longest comes first, so generations grow slowly.
- After generation 2^32 - 1 comes 1 again. So a key of a removed value finds nothing until its slot is used 2^32 - 1 more times.
- There are as many slots as the most values that were ever in it at the same time. They are not given back before the slab is dropped.
- It holds at most 2^32 values. Then `insert` gives the value back.
- One cannot walk over the values, only take them all out with `drain`.

It is not on crates.io. In `Cargo.toml`, with the commit to use:

```toml
generational_slab = { git = "https://github.com/SichangHe/generational_slab", rev = "..." }
```

## What is proven

The `ensures` of the functions in `src/lib.rs`: the slab does what a map from keys to values does. The helpers are in `src/proof.rs`.
Each function requires `is_ok()`. It holds from `new` on, and every function keeps it.

Trusted are Verus, the Rust compiler, and what `vstd` says of `Vec`, `VecDeque` and `Option`. That the oldest free slot comes first is
tested, not proven: do not rely on it.

`./verify.sh` checks the proofs. It needs `cargo-verus` 0.2026.12.20 in `PATH`. `cargo test` runs the tests.
