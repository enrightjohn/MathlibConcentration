# MathlibConcentration: McDiarmid's inequality and Efron-Stein for Mathlib

Lean 4 proofs of McDiarmid's bounded-differences inequality and the Efron-Stein inequality for product measures, written as candidate Mathlib contributions.
Status: draft. No PR has been opened.

## McDiarmid's inequality in one picture

If a quantity `f` depends on many independent inputs, and changing any single input moves `f` by at most `cᵢ`, then `f` stays close to its average:

    P( |f − E f| ≥ t )  ≤  2 · exp( −2t² / Σ cᵢ² )

Example: throw `n` balls into `n` bins and let `f` be the number of empty bins. Moving one ball changes `f` by at most 1, so the bound is `2·exp(−2t²/n)`.

<p align="center"><img src="docs/mcdiarmid/empty_bins.gif" alt="balls into bins" width="760"></p>

<p align="center"><img src="docs/mcdiarmid/tail_vs_bound.png" alt="simulated tails against the McDiarmid bound" width="480"></p>

More: [docs/mcdiarmid/](docs/mcdiarmid/README.md).

## Efron–Stein in one picture

Hold every input but one fixed, and wiggle that one input over its range. The variance of `f` is at most the sum, over the inputs, of how much `f` wiggles this way, averaged over where the other inputs sit:

    Var f  ≤  ½ · Σᵢ E[ (f − f⁽ⁱ⁾)² ]        (f⁽ⁱ⁾ is f with input i redrawn)

Example: 60 random points in a square and a near-optimal tour through them. Move one point over the whole square, keeping the others fixed. The tour re-routes, but its length changes by only a percent or two: nothing moves on the true scale (top curve), and the zoomed curve below shows the wiggle. Efron–Stein adds up this small wiggle over all the points to bound the variance of the tour length.

<p align="center"><img src="docs/efron_stein/es_tour_zoom.gif" alt="moving one point changes the tour length only slightly" width="900"></p>

For a plain sum of independent inputs the two sides are equal. In general the bound can only be larger, because the inputs' combined effects are counted once per input. McDiarmid's inequality needs a worst-case bound on each input's effect; Efron–Stein only needs this average, so it can be sharper (see [docs/efron_stein/](docs/efron_stein/README.md)).

## About this repository

Mathlib-style, Mathlib-only extraction (the Lean files import nothing but Mathlib) of:

* McDiarmid's inequality / bounded differences (sub-Gaussian MGF, tail bounds, `Var f ≤ ∑ c² / 4`)
* the Efron-Stein inequality for product measures

on an arbitrary `Fintype ι` with `Measure.pi`. The proofs are checked by Lean.

This is a small, general-purpose subset: about 1,050 lines of probability and measure theory. The results were first needed for a separate Lean formalization of
the Beardwood-Halton-Hammersley theorem (https://github.com/enrightjohn/BHH),
which stays outside Mathlib.

AI-assisted: written by John Enright together with Claude.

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
