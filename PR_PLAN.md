# Mathlib PR plan: McDiarmid / bounded differences and Efron-Stein

Local prep only (nothing pushed, no network). Source: `BHH/Concentration.lean`,
`EfronSteinAux.lean`, `McDiarmidGeneral.lean` (repo untouched). Compiled against the repo's pinned
Mathlib (v4.38.0-rc2, `.lake/packages/mathlib`, which is a symlink to the EnrightThesis copy).

## Files (Mathlib-shaped layout under `this repository/Mathlib/`)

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

Tools: `check.sh <relpath>` compiles one file against the repo's Mathlib using an overlay `build/`
(symlinks to Mathlib oleans plus my own oleans; Lean cannot shadow `Mathlib.*` otherwise).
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

Both now hold for an arbitrary `Fintype ι` (the repo version was `Fin n` only for Efron-Stein);
the `Fin n` core is private and transferred through `piFinCard`.

## Verification results

- Each file compiles with 0 errors and 0 warnings with `linter.mathlibStandardSet=true`,
  `maxSynthPendingDepth=3`; `#lint` passes (14 linters, 0 problems) on all four.
- No `sorry`, `admit`, `native_decide`, `open Classical`, or BHH import.
- `#print axioms` for every public theorem: only `propext, Classical.choice, Quot.sound`.
- All lines <= 100 characters; `module` + `public import` + `@[expose] public section` headers;
  no deprecated names (`Set.mem_setOf_eq` -> `Set.mem_ofPred_eq`).
- Existing Mathlib check (grep of `Mathlib/`): no McDiarmid, bounded differences, Efron-Stein or
  jackknife. Related but not duplicating: `HasSubgaussianMGF` and Hoeffding's lemma
  (`hasSubgaussianMGF_of_mem_Icc`, used as the slice step), Azuma-Hoeffding
  (`measure_sum_ge_le_of_HasCondSubgaussianMGF`, not enough for McDiarmid without a Doob
  martingale), `variance_le_sq_of_bounded` (Popoviciu, used), `MeasurePreserving.variance_fun_comp`
  (used), `integral_condVar_add_variance_condExp` in `Probability/CondVar.lean` (general law of
  total variance with sigma-algebras; PR 2 overlaps in spirit, see below).

## Proof length (reviewer view)

No proof exceeds 100 lines; longest statement+proof blocks:
`variance_pi_fin_le` 58 lines, `integral_exp_mul_sub_integral_prod_le` 50,
`integral_exp_mul_sub_integral_pi_fin_le` 44, `esTerm_partialMean_le` 37,
`variance_le_half_sum_esTerm_fin` 33, `HasBoundedDifferences.hasSubgaussianMGF` 33.
The original `mcdiarmid_pi_mgf_aux` (77 lines) and `variance_pi_le_aux` (90 lines) were split by
factoring out the product-space step (`integral_exp_mul_sub_integral_prod_le`, and
`variance_prod_eq_integral_variance_add` from PR 2), `HasBoundedDifferences.partialMean_finCons`
(shared by the MGF and variance inductions), and the Hoeffding slice lemma. Still likely to draw a
"split further" comment: `variance_pi_fin_le` (zero-coordinate case and slice Popoviciu step could be
separate lemmas) and `esTerm_partialMean_le` (the `set`/`hHeq` bookkeeping).

## Helpers that belong in separate (small) PRs or already generalise

These are general measure theory and could be sent first, independently of the probability files:
1. PR 1 as a whole (Pi/`Fin.cons`/`update` measure-preservation). Check with reviewers whether
   `measurePreserving_finCons_pi` should instead be stated via `MeasurableEquiv.piFinSuccAbove`
   (it is just `(measurePreserving_piFinSuccAbove μ 0).symm` with `Fin.succAbove 0 = Fin.succ`),
   and whether `piFinCard` duplicates something (grep found nothing; `piCongrLeft` is the base).
2. `exists_forall_mem_Icc_of_abs_sub_le` (oscillation bound implies values in `[m, m + c]`): currently
   private in `McDiarmid.lean`; general order/real lemma, could go in `Mathlib/Order/...` or
   `Analysis/...`, or be replaced by an existing `ciInf` lemma.
3. `integrable_of_abs_le`, `integrable_exp_mul_sub_of_abs_le`: private, bounded measurable => integrable
   on finite measure. Mathlib has `Integrable.of_bound`; reviewers will probably want them inlined or
   moved to `MeasureTheory/Function/L1Space`.
4. `integral_comp_of_measurePreserving` (private in `EfronStein.lean`): measurable (not embedding)
   `MeasurePreserving.integral_comp`; this is a missing Mathlib lemma (current one needs
   `MeasurableEmbedding`). Candidate for `MeasureTheory/Integral/Bochner/Basic.lean`.
5. `sq_integral_sub_le` (Jensen for a difference of means with possibly non-integrable parts): private
   in `EfronStein.lean`; general L2 fact.
6. PR 2 (`VarianceProd`): decide whether to keep as a concrete product-measure statement or derive it
   from `integral_condVar_add_variance_condExp` (needs conditional expectation on the product
   sigma-algebra; likely heavier, so the elementary route is justified, but expect the question).

## PR order (dependency order)

1. PR 1 `PiFinCons` (pure measure theory; smallest risk). Optionally split: (a) `finCons` pair,
   (b) `update` pair, (c) `piFinCard`; (c) is only needed to pass from `Fin n` to `Fintype ι`.
2. PR 2 `VarianceProd` (+ helper 4/5 if upstreamed separately first).
3. PR 3 `McDiarmid`. Reviewable split: 3a `HasBoundedDifferences` + sub-Gaussian MGF for
   `Fin n`/`Fintype` (everything above the `Tails` section), 3b tail bounds, 3c variance bound.
   3b/3c are small once 3a is in.
4. PR 4 `EfronStein` (parallel with 3).

## Status against current Mathlib master (2026-12-28, commit b7808c3)

Done in `~/github/_mathlib_master/mathlib4` (fresh clone, `lake exe cache get`, files copied in):
- The four modules build with 0 errors and 0 warnings; the toolchain is the same (v4.38.0-rc2), so
  the rebase needed no code changes.
- `lake exe mk_all` run (`Mathlib.lean` gains the four imports); `lake exe lint-style` clean; `#lint`
  clean (14 linters); axioms `propext, Classical.choice, Quot.sound` only.
- `references_additions.bib` entries inserted alphabetically into `docs/references.bib`; the
  `{cite}` warnings are gone. `scripts/lint-bib.sh` needs `bibtool` (not installed, not run).
- `lake shake` is not usable in this snapshot (CI has it commented out: "the old shake is no longer
  functional with the module system"); its output proposes removing `public import` from existing
  Mathlib files too, so it was ignored.
- Authors line is `John Enright, Claude` in all four headers (no TODO left).
- Reviewer-feedback items addressed:
  1. `iIndepFun` statements: `HasBoundedDifferences.hasSubgaussianMGF_of_iIndepFun`,
     `.measureReal_sub_integral_ge_le_of_iIndepFun`, `.measureReal_abs_sub_integral_ge_le_of_iIndepFun`,
     `.variance_le_of_iIndepFun`, and `efronStein_of_iIndepFun` (independent copy `X'`).
  2. Long proofs split: `variance_pi_fin_le` (now `variance_pi_zero_le` and `variance_slice_le`
     helpers) and `esTerm_partialMean_le` (now `integrable_esTerm_succ` and `esTerm_succ`).
  3. Overlap with `integral_condVar_add_variance_condExp`: explained in the `VarianceProd` module
     docstring (concrete slice variance, no σ-algebras on the product).
  4. Naming: left as is; names follow `HasSubgaussianMGF`/`measureReal_*` conventions. Expect
     bikeshedding once maintainers weigh in.

## Remaining

1. Copyright holder is `John Enright`; confirm this is what you want in the headers.
2. Rebase again just before opening PRs (master moves daily).
3. Optional: `MathlibTest/` examples; Azuma-based proof; sharper Efron-Stein variants.
4. Helper-lemma placement (see list above) and PR split are for the maintainers to steer.
