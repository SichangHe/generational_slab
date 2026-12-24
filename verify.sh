#!/bin/sh
# Checks the proofs, and that nothing is assumed.
cd "$(dirname "$0")" || exit 1
touch src/lib.rs
exec cargo verus focus "$@" -- --no-cheating
