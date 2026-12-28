# McDiarmid and Efron-Stein: files, statements and proposed PR split

Draft; no PR has been opened. Extracted from [BHH](https://github.com/enrightjohn/BHH)
(`BHH/Concentration.lean`, `EfronSteinAux.lean`, `McDiarmidGeneral.lean`). Compiled against Mathlib v4.38.0-rc2 (pinned in `lakefile.toml`).

## Files (Mathlib-shaped layout under `Mathlib/`)

| PR | File (suggested Mathlib path) | Lines | Depends on |
|----|-------------------------------|-------|-----------|
| 1 | `MeasureTheory/Constructions/PiFinCons.lean` | 163 | Mathlib only |
| 2 | `Probability/Moments/VarianceProd.lean` | 171 | Mathlib only |
| 3 | `Probability/Moments/McDiarmid.lean` | 462 | PR 1, PR 2 |
| 4 | `Probability/Moments/EfronStein.lean` | 258 | PR 1, PR 2 |

PR 3 and PR 4 are independent of each other. Alternative placement for 3 and 4:
`Mathlib/Probability/Concentration/McDiarmid.lean` and
`Mathlib/Probability/Inequalities/EfronStein.lean` (there is no such directory today; `Moments/` holds
`SubGaussian.lean`, which McDiarmid builds on, so `Moments/` is the lower-friction choice).

Tools: `check.sh <relpath>` compiles one file against Mathlib using an overlay `build/`
(symlinks to the Mathlib oleans plus the oleans of these files; Lean cannot shadow `Mathlib.*` otherwise).
`lint.sh` runs `linter.mathlibStandardSet=true` plus `#lint` on copies. `test/Check.lean` prints
axioms and has an instantiation smoke test. `references_additions.bib` has the three bib entries.

## Statements (all in `namespace ProbabilityTheory` unless noted)

### PR 1 `PiFinCons` (namespace `MeasureTheory`)
- `measurable_finCons_prod : Measurable fun q : Ω × (Fin n → Ω) => Fin.cons q.1 q.2`
- `measurePreserving_finCons_pi (μ : Fin (n+1) → Measure Ω) : MeasurePreserving Fin.cons-map
  ((μ 0).prod (Measure.pi fun j => μ j.succ)) (Measure.pi μ)`  (non-identical marginals)
- `integral_pi_fin_succ`: `∫ x, h x ∂pi μ = ∫ p, h (Fin.cons p.1 p.2) ∂((μ 0).prod (pi (μ ∘ succ)))`
- `measurable_update_prod`, `measurePreserving_update_prod_pi (μ : ι → Measure Ω) (i) :
  MeasurePreserving (fun q => update q.1 i q.2) ((pi μ).prod (μ i)) (pi μ)`  (any `Fintype ι`)
- `MeasurableEquiv.piFinCard ι Ω : (Fin (card ι) → Ω) ≃ᵐ (ι → Ω)`, `.piFinCard_update`,
  `measurePreserving_piFinCard`

### PR 2 `VarianceProd`
- `partialMean μ F y := ∫ a, F (a, y) ∂μ`, `measurable_partialMean`, `memLp_two_partialMean`,
  `integral_partialMean`, `ae_memLp_two_slice`
- `variance_prod_eq_integral_variance_add :
  Var F = ∫ y, Var (F (·, y)) ∂ν + Var (partialMean μ F)`  (law of total variance on `μ.prod ν`)
- `variance_prod_eq_half_integral_sq_add :
  Var F = ½ ∫∫ (F q - F (b, q.2))² + Var (partialMean μ F)`

### PR 3 `McDiarmid`
- `def HasBoundedDifferences (f : (ι → Ω) → ℝ) (c : ι → ℝ≥0)` (`|f x - f (update x i a)| ≤ c i`)
- `.abs_sub_le`, `.exists_abs_le`
- `HasBoundedDifferences.hasSubgaussianMGF (hc) (μ) (hf) :
  HasSubgaussianMGF (fun x => f x - ∫ f ∂pi μ) ((∑ c i ^ 2) / 4) (pi μ)`  (`Fintype ι`)
- `.measureReal_sub_integral_ge_le` (upper tail `exp (-2 t² / ∑ c²)`), `.measureReal_integral_sub_ge_le`
  (lower), `.measureReal_abs_sub_integral_ge_le` (two-sided, factor 2)
- `.variance_le : Var f ≤ (∑ c i ^ 2) / 4`

### PR 4 `EfronStein`
- `efronStein_pi (μ : ι → Measure Ω) (hf : Measurable f) (hL : MemLp f 2 (pi μ)) :
  Var f ≤ ½ ∑ i, ∫ p, (f p.1 - f (update p.1 i (p.2 i)))² ∂((pi μ).prod (pi μ))`
- `variance_pi_le_sum_integral_sq_sub_update` (without the factor ½)

All statements hold for an arbitrary `Fintype ι`; the `Fin n` core is private and transferred through
`piFinCard`. Each also has an `_of_iIndepFun` variant for independent random variables `X i`
(for example `HasBoundedDifferences.variance_le_of_iIndepFun`, `efronStein_of_iIndepFun`).

## Checks

- Each file compiles with 0 errors and 0 warnings with `linter.mathlibStandardSet=true` and
  `maxSynthPendingDepth=3`; `#lint` passes (14 linters) on all four.
- No `sorry`, `admit`, `native_decide`, `open Classical`, or BHH import.
- `#print axioms` for every public theorem: only `propext`, `Classical.choice`, `Quot.sound`.
- Builds against Mathlib master as of 2026-12-28 (commit b7808c3) with the same toolchain.
- Related existing Mathlib results: `HasSubgaussianMGF` and Hoeffding's lemma (used for the slice step),
  Azuma-Hoeffding (`measure_sum_ge_le_of_HasCondSubgaussianMGF`), `variance_le_sq_of_bounded`,
  `MeasurePreserving.variance_fun_comp`, and `integral_condVar_add_variance_condExp` (general law of
  total variance; `VarianceProd` gives the concrete product-measure version, see its module docstring).

## Proposed PR order

1. `PiFinCons` (pure measure theory).
2. `VarianceProd`.
3. `McDiarmid`.
4. `EfronStein` (independent of 3).

## Open questions for reviewers

- Placement: `Probability/Moments/` (next to `SubGaussian.lean`) or a new `Probability/Concentration/`.
- Whether `VarianceProd` should instead be derived from `integral_condVar_add_variance_condExp`.
- Whether `measurePreserving_finCons_pi` should be stated via `MeasurableEquiv.piFinSuccAbove`.
- Whether a few private helpers (`integral_comp_of_measurePreserving`, `sq_integral_sub_le`,
  `exists_forall_mem_Icc_of_abs_sub_le`) belong elsewhere in Mathlib.
