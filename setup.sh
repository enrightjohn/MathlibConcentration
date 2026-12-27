#!/bin/bash
# Builds build/ : a symlink overlay of the Mathlib oleans of a Lean project that has Mathlib built
# (needed because Lean cannot shadow Mathlib.* modules from a second search-path entry).
# usage: ./setup.sh [path/to/project-with-built-mathlib]   (default: $MATHLIB_PROJECT or ../BHHLean)
P="$(cd "$(dirname "$0")" && pwd)"
R="${1:-${MATHLIB_PROJECT:-$P/../BHHLean}}"
L="$R/.lake/packages/mathlib/.lake/build/lib/lean"
[ -d "$L" ] || { echo "no built Mathlib at $L"; exit 1; }
mkdir -p "$P/build"
find "$P/build" -type l -delete
(cd "$L" && find . -type f -o -type l) | while read -r f; do
  mkdir -p "$P/build/$(dirname "$f")"
  ln -sf "$L/$f" "$P/build/$f"
done
echo "overlay ready: $P/build -> $L"
