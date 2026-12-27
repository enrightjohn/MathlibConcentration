#!/bin/bash
# Runs the Mathlib standard-set linters and #lint on a generated copy of each file (no olean written).
# Run check.sh on the files (in dependency order) first. Same environment as check.sh.
P="$(cd "$(dirname "$0")" && pwd)"
R="${MATHLIB_PROJECT:-$P/../BHHLean}"
cd "$R" || exit 1; LP=$(lake env printenv LEAN_PATH); LEAN=$(lake env which lean)
for f in Mathlib/MeasureTheory/Constructions/PiFinCons Mathlib/Probability/Moments/VarianceProd Mathlib/Probability/Moments/McDiarmid Mathlib/Probability/Moments/EfronStein; do
  echo "=== $f"
  mkdir -p "$P/lintcopy/$(dirname "$f")"
  # insert `import Batteries.Linter` after the last `public import`, append `#lint`
  awk '{l[NR]=$0} /^public import/{last=NR} END{for(i=1;i<=NR;i++){print l[i]; if(i==last)print "import Batteries.Linter"}; print ""; print "#lint"}' "$P/$f.lean" > "$P/lintcopy/$f.lean"
  LEAN_PATH=$P/build:$LP $LEAN --root="$P/lintcopy" -Dlinter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 "$P/lintcopy/$f.lean" 2>&1
done
