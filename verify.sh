#!/bin/sh
# Checks the proofs, and that nothing is assumed.
cd "$(dirname "$0")" || exit 1
if grep -nE 'assume|admit|external|verus::trusted' src/*.rs; then echo "something is assumed"; exit 1; fi
touch src/lib.rs
exec cargo verus build "$@"
