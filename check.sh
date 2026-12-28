#!/bin/bash
# usage: check.sh Mathlib/Path/File.lean ; compiles against Mathlib using the overlay in build/
# (run ./setup.sh once first). Project providing Mathlib: $MATHLIB_PROJECT, default: this directory, after `lake exe cache get`; any Lean project with built Mathlib works.
P="$(cd "$(dirname "$0")" && pwd)"
R="${MATHLIB_PROJECT:-$P}"
f=$1
o=$P/build/${f%.lean}.olean
mkdir -p "$(dirname "$o")"
cd "$R" || exit 1
LP=$(lake env printenv LEAN_PATH)
LEAN=$(lake env which lean)
LEAN_PATH=$P/build:$LP $LEAN --root="$P" -o "$o" "$P/$f"
