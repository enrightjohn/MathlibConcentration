# MathlibPRPrep: McDiarmid's inequality and Efron-Stein for Mathlib

Status: **draft, not yet discussed with Mathlib maintainers.** No PR has been opened.

Mathlib-style, Mathlib-only extraction (no dependency on BHHLean) of:

* McDiarmid's inequality / bounded differences (sub-Gaussian MGF, tail bounds, `Var f ≤ ∑ c² / 4`)
* the Efron-Stein inequality for product measures

on an arbitrary `Fintype ι` with `Measure.pi`. The proofs are checked by Lean. The work originates
in https://github.com/enwrong/BHHLean (private for now).

**AI-assisted:** written by John Enright together with Claude (Anthropic). Treat it as
needing the same scrutiny as any contribution and expect style changes.

## Files (path in this repo = intended Mathlib path)

| File | Contents | Depends on |
|------|----------|-----------|
| `Mathlib/MeasureTheory/Constructions/PiFinCons.lean` | `Measure.pi` vs `Fin.cons` / `Function.update`, `piFinCard` | Mathlib |
| `Mathlib/Probability/Moments/VarianceProd.lean` | law of total variance on `μ.prod ν` | Mathlib |
| `Mathlib/Probability/Moments/McDiarmid.lean` | `HasBoundedDifferences`, McDiarmid tails, variance bound | the two above |
| `Mathlib/Probability/Moments/EfronStein.lean` | `efronStein_pi` | the first two |

Other: `PR_PLAN.md` (statements, verification, open questions), `references_additions.bib`
(entries for `docs/references.bib` in Mathlib), `test/Check.lean` (axiom check and `#lint`),
`docs/ZULIP_DRAFT.md` (draft discussion post).

## Proposed PR split (see `PR_PLAN.md`)

1. `PiFinCons` (pure measure theory)
2. `VarianceProd`
3. `McDiarmid` (independent of 4)
4. `EfronStein` (independent of 3)

## Checking

Needs a Lean project with Mathlib built (default `../BHHLean`; override with `MATHLIB_PROJECT`).
Mathlib version used: the one pinned there (Lean v4.38.0-rc2).

```
./setup.sh                      # once: build/ = symlink overlay of the Mathlib oleans
./check.sh Mathlib/MeasureTheory/Constructions/PiFinCons.lean   # then VarianceProd, McDiarmid, EfronStein
./lint.sh                       # mathlibStandardSet linters + #lint on generated copies in lintcopy/
```

`build/` and `lintcopy/` are generated and git-ignored.

## License

Apache 2.0 (same as Mathlib), see `LICENSE`. Copyright (c) 2026 John Enright; authors John Enright
and Claude (Anthropic).
