#!/bin/bash
# Builds build/ : a symlink overlay of the Mathlib oleans of a Lean project that has Mathlib built
# (needed because Lean cannot shadow Mathlib.* modules from a second search-path entry).
# usage: ./setup.sh [path/to/project-with-built-mathlib]   (default: $MATHLIB_PROJECT or this directory)
P="$(cd "$(dirname "$0")" && pwd)"
R="${1:-${MATHLIB_PROJECT:-$P}}"
L="$R/.lake/packages/mathlib/.lake/build/lib/lean"
# `lake exe cache get` run in this project unpacks the oleans into its own .lake/build
[ -f "$L/Mathlib.olean" ] || L="$R/.lake/build/lib/lean"
[ -f "$L/Mathlib.olean" ] || { echo "no built Mathlib under $R/.lake (run: lake exe cache get)"; exit 1; }
mkdir -p "$P/build"
find "$P/build" -type l -delete
python3 -I - "$L" "$P/build" <<'PY'
import os, sys
src, dst = sys.argv[1], sys.argv[2]
for root, _, files in os.walk(src):
    rel = os.path.relpath(root, src)
    os.makedirs(os.path.join(dst, rel), exist_ok=True)
    for f in files:
        d = os.path.join(dst, rel, f)
        if os.path.lexists(d): os.remove(d)
        os.symlink(os.path.join(root, f), d)
PY
echo "overlay ready: $P/build -> $L"
