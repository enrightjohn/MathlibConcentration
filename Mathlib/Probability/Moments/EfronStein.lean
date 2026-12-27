/-
Copyright (c) 2026 John Enright. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Enright, Claude (Anthropic)
-/
module

public import Mathlib.MeasureTheory.Constructions.PiFinCons
public import Mathlib.Probability.Moments.VarianceProd

/-!
# The Efron-Stein inequality

Let `μ : ι → Measure Ω` be a finite family of probability measures and `X ∼ Measure.pi μ` a vector
of independent coordinates.  Let `X' ∼ Measure.pi μ` be an independent copy and `X⁽ⁱ⁾` the vector
`X` with coordinate `i` replaced by `X' i`.  The Efron-Stein inequality bounds the variance of a
square-integrable function `f` of `X` by
`Var f ≤ ½ ∑ i, 𝔼 [(f X - f X⁽ⁱ⁾) ^ 2]`.

The proof is by induction on the number of coordinates, using the law of total variance
(`ProbabilityTheory.variance_prod_eq_half_integral_sq_add`) for the first coordinate and Jensen's
inequality for the partial mean over the first coordinate.

## Main statements

* `ProbabilityTheory.efronStein_pi`: the Efron-Stein inequality.
* `ProbabilityTheory.variance_pi_le_sum_integral_sq_sub_update`: the weaker form without the
  factor `½`.

## References

* {cite "efron1981"}[B. Efron, C. Stein, *The jackknife estimate of variance*, 1981]
* {cite "boucheron2013"}[S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*,
  Theorem 3.1]
-/

@[expose] public section

open MeasureTheory Function
open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

section Aux

private theorem integral_comp_of_measurePreserving {X X' : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] {m : Measure X} {m' : Measure X'} {φ : X → X'}
    (hφ : MeasurePreserving φ m m') {g : X' → ℝ} (hg : Measurable g) :
    ∫ x, g (φ x) ∂m = ∫ x', g x' ∂m' := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Jensen's inequality for a difference of means. -/
private theorem sq_integral_sub_le {u v : Ω → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hd : Integrable (fun a => (u a - v a) ^ 2) μ) (hu : Measurable u) (hv : Measurable v) :
    (∫ a, u a ∂μ - ∫ a, v a ∂μ) ^ 2 ≤ ∫ a, (u a - v a) ^ 2 ∂μ := by
  have hdL : MemLp (fun a => u a - v a) 2 μ :=
    (memLp_two_iff_integrable_sq (hu.sub hv).aestronglyMeasurable).2 hd
  have hsq : ∀ {w : Ω → ℝ}, MemLp w 2 μ → (∫ a, w a ∂μ) ^ 2 ≤ ∫ a, w a ^ 2 ∂μ := fun {w} hw => by
    have := variance_eq_sub hw
    have h0 := variance_nonneg w μ
    simp only [Pi.pow_apply] at this
    linarith
  by_cases hi : Integrable u μ
  · have hj : Integrable v μ := by
      refine (hi.sub (hdL.integrable one_le_two)).congr ?_
      filter_upwards with a
      simp
    have := hsq hdL
    rwa [integral_sub hi hj] at this
  · have hj : ¬ Integrable v μ := fun hj => hi (by
      refine ((hdL.integrable one_le_two).add hj).congr ?_
      filter_upwards with a
      simp)
    rw [integral_undef hi, integral_undef hj]
    simpa using integral_nonneg fun a => sq_nonneg (u a - v a)

end Aux

section Term

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th Efron-Stein term, as an integral over `Measure.pi μ` and an independent sample from
`μ i` replacing the coordinate `i`. -/
private noncomputable def esTerm (μ : ι → Measure Ω) (i : ι) (f : (ι → Ω) → ℝ) : ℝ :=
  ∫ q, (f q.1 - f (update q.1 i q.2)) ^ 2 ∂((Measure.pi μ).prod (μ i))

private theorem integrable_esTerm (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    {f : (ι → Ω) → ℝ} (hL : MemLp f 2 (Measure.pi μ)) :
    Integrable (fun q : (ι → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) :=
  ((hL.comp_measurePreserving measurePreserving_fst).sub
    (hL.comp_measurePreserving (measurePreserving_update_prod_pi μ i))).integrable_sq

omit [Fintype ι] in
private theorem measurable_sq_sub_update {f : (ι → Ω) → ℝ} (hf : Measurable f) (i : ι) :
    Measurable fun q : (ι → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2 :=
  ((hf.comp measurable_fst).sub (hf.comp (measurable_update_prod i))).pow_const 2

/-- `esTerm` as an integral over two independent copies of the whole vector. -/
private theorem integral_resample_eq_esTerm (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : (ι → Ω) → ℝ} (hf : Measurable f) :
    ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ))
      = esTerm μ i f :=
  integral_comp_of_measurePreserving
    (g := fun q : (ι → Ω) × Ω => (f q.1 - f (update q.1 i q.2)) ^ 2)
    ((MeasurePreserving.id _).prod (measurePreserving_eval μ i)) (measurable_sq_sub_update hf i)

end Term

section Fin

variable {n : ℕ}

/-- `Fin.cons` on the first factor, with a spectator factor `m`. -/
private theorem measurePreserving_finCons_prod_left (μ : Fin (n + 1) → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (m : Measure Ω) [IsProbabilityMeasure m] :
    MeasurePreserving
      (fun r : Ω × ((Fin n → Ω) × Ω) => ((Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω), r.2.2))
      ((μ 0).prod ((Measure.pi fun j : Fin n => μ j.succ).prod m))
      ((Measure.pi μ).prod m) :=
  ((measurePreserving_finCons_pi μ).prod (MeasurePreserving.id m)).comp
    (measurePreserving_prodAssoc (μ 0) _ m).symm

/-- The Efron-Stein term of the first coordinate, as an iterated integral. -/
private theorem esTerm_zero (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    esTerm μ 0 f = ∫ q, ∫ b, (f (Fin.cons q.1 q.2) - f (Fin.cons b q.2)) ^ 2 ∂(μ 0)
      ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
  have hmp : MeasurePreserving
      (fun r : (Ω × (Fin n → Ω)) × Ω => ((Fin.cons r.1.1 r.1.2 : Fin (n + 1) → Ω), r.2))
      (((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).prod (μ 0))
      ((Measure.pi μ).prod (μ 0)) :=
    (measurePreserving_finCons_pi μ).prod (MeasurePreserving.id (μ 0))
  have h1 := integral_comp_of_measurePreserving hmp (measurable_sq_sub_update hf 0)
  have hint : Integrable (fun r : (Ω × (Fin n → Ω)) × Ω =>
      (f (Fin.cons r.1.1 r.1.2 : Fin (n + 1) → Ω)
        - f (update (Fin.cons r.1.1 r.1.2 : Fin (n + 1) → Ω) 0 r.2)) ^ 2) _ :=
    hmp.integrable_comp_of_integrable (integrable_esTerm μ 0 hL)
  unfold esTerm
  rw [← h1, integral_prod _ hint]
  simp only [Fin.update_cons_zero]

/-- Conditioning on the first coordinate does not increase the Efron-Stein terms of the others
(Jensen). -/
private theorem esTerm_partialMean_le (μ : Fin (n + 1) → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (Fin (n + 1) → Ω) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) (j : Fin n) :
    esTerm (fun k : Fin n => μ k.succ) j
        (partialMean (μ 0) (fun q : Ω × (Fin n → Ω) => f (Fin.cons q.1 q.2)))
      ≤ esTerm μ j.succ f := by
  set ν : Measure (Fin n → Ω) := Measure.pi fun k : Fin n => μ k.succ with hν
  set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
  have hFm : Measurable F := hf.comp measurable_finCons_prod
  have hFL : MemLp F 2 ((μ 0).prod ν) := hL.comp_measurePreserving (measurePreserving_finCons_pi μ)
  set H : Ω × ((Fin n → Ω) × Ω) → ℝ :=
    fun r => (F (r.1, r.2.1) - F (r.1, update r.2.1 j r.2.2)) ^ 2 with hH
  have hHeq : (fun r : Ω × ((Fin n → Ω) × Ω) =>
      (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
        f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2) = H := by
    funext r
    simp only [hH, hFdef, Fin.cons_update]
  have hmp := measurePreserving_finCons_prod_left μ (μ j.succ)
  have hHint : Integrable H ((μ 0).prod (ν.prod (μ j.succ))) := by
    have : Integrable (fun r : Ω × ((Fin n → Ω) × Ω) =>
        (f (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) -
          f (update (Fin.cons r.1 r.2.1 : Fin (n + 1) → Ω) j.succ r.2.2)) ^ 2)
        ((μ 0).prod (ν.prod (μ j.succ))) :=
      hmp.integrable_comp_of_integrable (integrable_esTerm μ j.succ hL)
    rwa [hHeq] at this
  have hS : esTerm μ j.succ f = ∫ r, H r ∂((μ 0).prod (ν.prod (μ j.succ))) := by
    rw [esTerm, ← integral_comp_of_measurePreserving hmp (measurable_sq_sub_update hf j.succ)]
    exact congrArg _ hHeq
  rw [hS, integral_prod_symm _ hHint]
  refine integral_mono_ae (integrable_esTerm (fun k : Fin n => μ k.succ) j
    (memLp_two_partialMean hFm hFL)) hHint.integral_prod_right ?_
  filter_upwards [hHint.prod_left_ae] with r hr
  exact sq_integral_sub_le (μ 0) (u := fun a => F (a, r.1))
    (v := fun a => F (a, update r.1 j r.2)) hr (hFm.comp measurable_prodMk_right)
    (hFm.comp measurable_prodMk_right)

/-- Efron-Stein by induction on `n`, in the `esTerm` form. -/
private theorem variance_le_half_sum_esTerm_fin :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ), Measurable f → MemLp f 2 (Measure.pi μ) →
      variance f (Measure.pi μ) ≤ (1 / 2) * ∑ i : Fin n, esTerm μ i f := by
  intro n
  induction n with
  | zero =>
    intro μ _ f hf hL
    rw [variance_eq_sub hL, Measure.pi_of_empty]
    simp
  | succ n ih =>
    intro μ _ f hf hL
    set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
    have hFm : Measurable F := hf.comp measurable_finCons_prod
    have hFL : MemLp F 2 ((μ 0).prod (Measure.pi fun k : Fin n => μ k.succ)) :=
      hL.comp_measurePreserving (measurePreserving_finCons_pi μ)
    have hvar : variance f (Measure.pi μ)
        = variance F ((μ 0).prod (Measure.pi fun k : Fin n => μ k.succ)) :=
      ((measurePreserving_finCons_pi μ).variance_fun_comp hf.aemeasurable).symm
    have hA := ih (fun k : Fin n => μ k.succ) (partialMean (μ 0) F)
      (measurable_partialMean hFm) (memLp_two_partialMean hFm hFL)
    rw [hvar, variance_prod_eq_half_integral_sq_add hFm hFL, Fin.sum_univ_succ,
      ← esTerm_zero μ hf hL]
    have hsum : ∑ j : Fin n, esTerm (fun k : Fin n => μ k.succ) j (partialMean (μ 0) F)
        ≤ ∑ j : Fin n, esTerm μ j.succ f :=
      Finset.sum_le_sum fun j _ => esTerm_partialMean_le μ hf hL j
    linarith

end Fin

/-- **Efron-Stein inequality** for independent (not necessarily identically distributed)
coordinates: `Var f ≤ ½ ∑ i, 𝔼 [(f X - f X⁽ⁱ⁾) ^ 2]`, where `X⁽ⁱ⁾` is `X` with coordinate `i`
replaced by the `i`-th coordinate of an independent copy. -/
theorem efronStein_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → Ω) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ)
      ≤ (1 / 2) * ∑ i : ι,
          ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  simp_rw [integral_resample_eq_esTerm μ _ hf]
  -- transport to `Fin (card ι)`
  have hmp := measurePreserving_piFinCard μ
  have key := variance_le_half_sum_esTerm_fin _ (fun j => μ ((Fintype.equivFin ι).symm j))
    (f ∘ MeasurableEquiv.piFinCard ι Ω) (hf.comp (MeasurableEquiv.piFinCard ι Ω).measurable)
    (hL.comp_measurePreserving hmp)
  have hv : variance (f ∘ MeasurableEquiv.piFinCard ι Ω)
      (Measure.pi fun j => μ ((Fintype.equivFin ι).symm j)) = variance f (Measure.pi μ) :=
    hmp.variance_fun_comp hf.aemeasurable
  have hterm : ∀ j, esTerm (fun j => μ ((Fintype.equivFin ι).symm j)) j
      (f ∘ MeasurableEquiv.piFinCard ι Ω) = esTerm μ ((Fintype.equivFin ι).symm j) f := fun j => by
    unfold esTerm
    have := integral_comp_of_measurePreserving
      (hmp.prod (MeasurePreserving.id (μ ((Fintype.equivFin ι).symm j))))
      (measurable_sq_sub_update hf ((Fintype.equivFin ι).symm j))
    simpa [Function.comp, MeasurableEquiv.piFinCard_update] using this
  rw [hv] at key
  simp_rw [hterm] at key
  rwa [(Fintype.equivFin ι).symm.sum_comp fun i => esTerm μ i f] at key

/-- Weaker form of `efronStein_pi` without the factor `½`:
`Var f ≤ ∑ i, 𝔼 [(f X - f X⁽ⁱ⁾) ^ 2]`. -/
theorem variance_pi_le_sum_integral_sq_sub_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → Ω) → ℝ}
    (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ)
      ≤ ∑ i : ι,
          ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  have h := efronStein_pi μ hf hL
  have hnn : 0 ≤ ∑ i : ι,
      ∫ p, (f p.1 - f (update p.1 i (p.2 i))) ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  linarith

end ProbabilityTheory
