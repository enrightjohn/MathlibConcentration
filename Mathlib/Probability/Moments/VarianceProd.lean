/-
Copyright (c) 2026 John Enright. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Enright, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-!
# Variance on a product space and partial means

For `F : Ω × Y → ℝ` and a measure `μ` on `Ω`, the *partial mean* `partialMean μ F : Y → ℝ` is
`y ↦ ∫ a, F (a, y) ∂μ`.  We prove the law of total variance for `μ.prod ν` in two forms and
the fact that the partial mean of an `L²` function is `L²`.

## Main statements

* `ProbabilityTheory.partialMean`: integration of the first variable.
* `ProbabilityTheory.variance_prod_eq_integral_variance_add`: the law of total variance,
  `Var F = ∫ y, Var (F (·, y)) ∂ν + Var (partialMean μ F)`.
* `ProbabilityTheory.variance_prod_eq_half_integral_sq_add`: the symmetrised form
  `Var F = ½ ∫∫∫ (F (a, y) - F (b, y))² + Var (partialMean μ F)`, used for the Efron-Stein
  inequality.

## Relation to `condVar`

`ProbabilityTheory.integral_condVar_add_variance_condExp` (in `Probability/CondVar.lean`) is the
general law of total variance for a sub-σ-algebra.  Here we give the concrete product-measure
version, in which the conditional variance is the explicit slice variance
`y ↦ Var (F (·, y))` and the conditional expectation is `partialMean`.  This avoids conditional
expectations and σ-algebras on `Ω × Y`, which is what the induction over coordinates in
`McDiarmid.lean` and `EfronStein.lean` needs.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- The partial mean of `F : Ω × Y → ℝ`: integrate out the first variable against `μ`. -/
noncomputable def partialMean (μ : Measure Ω) (F : Ω × Y → ℝ) (y : Y) : ℝ :=
  ∫ a, F (a, y) ∂μ

section Variance

variable {μ : Measure Ω} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {F : Ω × Y → ℝ}

/-- Almost every slice of an `L²` function on a product is `L²`. -/
theorem ae_memLp_two_slice (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun a => F (a, y)) 2 μ := by
  filter_upwards [hL.integrable_sq.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq (hF.comp measurable_prodMk_right).aestronglyMeasurable).2 hy

theorem measurable_partialMean (hF : Measurable F) : Measurable (partialMean μ F) :=
  (StronglyMeasurable.integral_prod_left (μ := μ) (f := fun a y => F (a, y))
    hF.stronglyMeasurable).measurable

private theorem sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] {h : X → ℝ} (hh : MemLp h 2 m) :
    (∫ x, h x ∂m) ^ 2 ≤ ∫ x, h x ^ 2 ∂m := by
  have := variance_eq_sub hh
  have h0 := variance_nonneg h m
  simp only [Pi.pow_apply] at this
  linarith

private theorem integrable_integral_sq (hL : MemLp F 2 (μ.prod ν)) :
    Integrable (fun y => ∫ a, F (a, y) ^ 2 ∂μ) ν :=
  hL.integrable_sq.integral_prod_right

/-- The partial mean of an `L²` function is `L²`. -/
theorem memLp_two_partialMean (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    MemLp (partialMean μ F) 2 ν := by
  refine (memLp_two_iff_integrable_sq (measurable_partialMean hF).aestronglyMeasurable).2 ?_
  refine (integrable_integral_sq hL).mono'
    ((measurable_partialMean hF).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_memLp_two_slice hF hL] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_integral_sq hy

theorem integral_partialMean (hL : MemLp F 2 (μ.prod ν)) :
    ∫ y, partialMean μ F y ∂ν = ∫ q, F q ∂(μ.prod ν) := by
  rw [integral_prod_symm F (hL.integrable one_le_two)]
  rfl

private theorem integral_sq_prod_eq (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, F q ^ 2 ∂(μ.prod ν) = ∫ y, ∫ a, F (a, y) ^ 2 ∂μ ∂ν :=
  integral_prod_symm (fun q => F q ^ 2) hL.integrable_sq

private theorem memLp_two_partialMean_snd (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    MemLp (fun q : Ω × Y => partialMean μ F q.2) 2 (μ.prod ν) :=
  (memLp_two_partialMean hF hL).comp_measurePreserving measurePreserving_snd

private theorem integral_mul_partialMean (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, F q * partialMean μ F q.2 ∂(μ.prod ν) = ∫ y, partialMean μ F y ^ 2 ∂ν := by
  have hint : Integrable (fun q => F q * partialMean μ F q.2) (μ.prod ν) :=
    hL.integrable_mul (memLp_two_partialMean_snd hF hL)
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [integral_mul_const, partialMean, sq]

private theorem integrable_integral_sq_snd (hL : MemLp F 2 (μ.prod ν)) :
    Integrable (fun q : Ω × Y => ∫ a, F (a, q.2) ^ 2 ∂μ) (μ.prod ν) :=
  measurePreserving_snd.integrable_comp_of_integrable (integrable_integral_sq hL)

private theorem integral_integral_sq_snd (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q : Ω × Y, ∫ a, F (a, q.2) ^ 2 ∂μ ∂(μ.prod ν) = ∫ y, ∫ a, F (a, y) ^ 2 ∂μ ∂ν := by
  rw [integral_prod_symm _ (integrable_integral_sq_snd hL)]
  simp

/-- **Law of total variance** on a product of probability spaces. -/
theorem variance_prod_eq_integral_variance_add (hF : Measurable F)
    (hL : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν)
      = ∫ y, variance (fun a => F (a, y)) μ ∂ν + variance (partialMean μ F) ν := by
  have hAL := memLp_two_partialMean hF hL
  have hsl : ∀ᵐ y ∂ν, variance (fun a => F (a, y)) μ
      = (∫ a, F (a, y) ^ 2 ∂μ) - partialMean μ F y ^ 2 := by
    filter_upwards [ae_memLp_two_slice hF hL] with y hy
    rw [variance_eq_sub hy]
    rfl
  rw [integral_congr_ae hsl, integral_sub (integrable_integral_sq hL) hAL.integrable_sq,
    variance_eq_sub hL, variance_eq_sub hAL, integral_partialMean hL]
  simp only [Pi.pow_apply]
  rw [integral_sq_prod_eq hL]
  ring

private theorem integral_sq_sub_slice (u : ℝ) {v : Ω → ℝ} (hv : MemLp v 2 μ) :
    ∫ b, (u - v b) ^ 2 ∂μ = u ^ 2 - 2 * u * ∫ b, v b ∂μ + ∫ b, v b ^ 2 ∂μ := by
  have h1 : Integrable v μ := hv.integrable one_le_two
  have h2 : Integrable (fun b => v b ^ 2) μ := hv.integrable_sq
  have : ∀ b, (u - v b) ^ 2 = (u ^ 2 - 2 * u * v b) + v b ^ 2 := fun b => by ring
  simp_rw [this]
  have h3 : Integrable (fun b => u ^ 2 - 2 * u * v b) μ :=
    (integrable_const _).sub (h1.const_mul _)
  rw [integral_add h3 h2, integral_sub (integrable_const _) (h1.const_mul _), integral_const,
    integral_const_mul]
  simp

private theorem integral_integral_sq_sub (hF : Measurable F) (hL : MemLp F 2 (μ.prod ν)) :
    ∫ q, ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ ∂(μ.prod ν)
      = 2 * ∫ q, F q ^ 2 ∂(μ.prod ν) - 2 * ∫ y, partialMean μ F y ^ 2 ∂ν := by
  have hint : Integrable (fun q => F q * partialMean μ F q.2) (μ.prod ν) :=
    hL.integrable_mul (memLp_two_partialMean_snd hF hL)
  have hae : ∀ᵐ q ∂(μ.prod ν), ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ
      = F q ^ 2 - 2 * (F q * partialMean μ F q.2) + ∫ a, F (a, q.2) ^ 2 ∂μ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
      (ae_memLp_two_slice hF hL)] with q hq
    rw [integral_sq_sub_slice _ hq]
    simp only [partialMean]
    ring
  have h4 : Integrable (fun q => F q ^ 2 - 2 * (F q * partialMean μ F q.2)) (μ.prod ν) :=
    hL.integrable_sq.sub (hint.const_mul 2)
  rw [integral_congr_ae hae, integral_add h4 (integrable_integral_sq_snd hL),
    integral_sub hL.integrable_sq (hint.const_mul 2), integral_const_mul,
    integral_mul_partialMean hF hL, integral_integral_sq_snd hL, ← integral_sq_prod_eq hL]
  ring

/-- Variance on a product space in "symmetrised" form (used for the Efron-Stein inequality):
`Var F = ½ ∫∫ (F (a, y) - F (b, y))² + Var (partialMean μ F)`. -/
theorem variance_prod_eq_half_integral_sq_add (hF : Measurable F)
    (hL : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν)
      = (1 / 2) * ∫ q, ∫ b, (F q - F (b, q.2)) ^ 2 ∂μ ∂(μ.prod ν)
        + variance (partialMean μ F) ν := by
  rw [integral_integral_sq_sub hF hL, variance_eq_sub hL,
    variance_eq_sub (memLp_two_partialMean hF hL), integral_partialMean hL]
  simp only [Pi.pow_apply]
  ring

end Variance

end ProbabilityTheory
