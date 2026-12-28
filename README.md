# MathlibConcentration: McDiarmid's inequality and Efron-Stein for Mathlib

Status: **draft.** No PR has been opened.

New to McDiarmid's inequality? Start with the plain-English explainer with figures and an animation: [docs/mcdiarmid/](docs/mcdiarmid/README.md).

Mathlib-style, Mathlib-only extraction (the Lean files import nothing but Mathlib) of:

* McDiarmid's inequality / bounded differences (sub-Gaussian MGF, tail bounds, `Var f ≤ ∑ c² / 4`)
* the Efron-Stein inequality for product measures

on an arbitrary `Fintype ι` with `Measure.pi`. The proofs are checked by Lean.

This is a small, general-purpose subset (about 1,050 lines of probability and measure theory), not a
port of any larger development. The results were first needed for a separate Lean formalization of
the Beardwood-Halton-Hammersley theorem (https://github.com/enrightjohn/BHH),
which stays outside Mathlib.

**AI-assisted:** written by John Enright together with Claude.

## Files (path in this repo = intended Mathlib path)

| File | Contents | Depends on |
|------|----------|-----------|
| `Mathlib/MeasureTheory/Constructions/PiFinCons.lean` | `Measure.pi` vs `Fin.cons` / `Function.update`, `piFinCard` | Mathlib |
| `Mathlib/Probability/Moments/VarianceProd.lean` | law of total variance on `μ.prod ν` | Mathlib |
| `Mathlib/Probability/Moments/McDiarmid.lean` | `HasBoundedDifferences`, McDiarmid tails, variance bound | the two above |
| `Mathlib/Probability/Moments/EfronStein.lean` | `efronStein_pi` | the first two |

Other: `PR_PLAN.md` (statements, verification, open questions), `references_additions.bib`
(entries for `docs/references.bib` in Mathlib), `test/Check.lean` (axiom check and `#lint`).

## Proposed PR split (see `PR_PLAN.md`)

1. `PiFinCons` (pure measure theory)
2. `VarianceProd`
3. `McDiarmid` (independent of 4)
4. `EfronStein` (independent of 3)

## Checking

Needs a built Mathlib. This directory pins Mathlib v4.38.0-rc2 (`lakefile.toml`), so a fresh clone needs only:

```
lake exe cache get              # once: downloads Mathlib and its prebuilt oleans
./setup.sh                      # once: build/ = symlink overlay of the Mathlib oleans
./check.sh Mathlib/MeasureTheory/Constructions/PiFinCons.lean   # then VarianceProd, McDiarmid, EfronStein
./lint.sh                       # mathlibStandardSet linters + #lint on generated copies in lintcopy/
```

To use a different Lean project that already has Mathlib built, set `MATHLIB_PROJECT` to its path.
`build/` and `lintcopy/` are generated and git-ignored.

## License

Apache 2.0 (same as Mathlib), see `LICENSE`. Copyright (c) 2026 John Enright; author John Enright.
