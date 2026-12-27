/-
Copyright (c) 2026 John Enright. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Enright, Claude (Anthropic)
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Peeling off coordinates of a finite product measure

Measure-preserving maps and integral identities used to argue by induction on the number of
coordinates of `Measure.pi μ`, where `μ : Fin (n + 1) → Measure Ω`.

## Main statements

* `MeasureTheory.measurable_finCons_prod`: `Fin.cons` is measurable on `Ω × (Fin n → Ω)`.
* `MeasureTheory.measurePreserving_finCons_pi`: `Fin.cons` sends `μ 0 ⊗ Measure.pi (μ ∘ succ)` to
  `Measure.pi μ`.
* `MeasureTheory.integral_pi_fin_succ`: the corresponding formula for integrals.
* `MeasureTheory.measurePreserving_update_prod_pi`: replacing coordinate `i` by an independent
  `μ i`-sample preserves `Measure.pi μ`.
* `MeasurableEquiv.piFinCard`: the measurable equivalence `(Fin (card ι) → Ω) ≃ᵐ (ι → Ω)`, which
  is measure preserving for product measures (`MeasureTheory.measurePreserving_piFinCard`) and
  commutes with `Function.update` (`MeasurableEquiv.piFinCard_update`), used to deduce results for
  a finite index type from the case `Fin n`.
-/

@[expose] public section

open Function
open scoped MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

section FinCons

variable {n : ℕ}

theorem measurable_finCons_prod :
    Measurable fun q : Ω × (Fin n → Ω) => (Fin.cons q.1 q.2 : Fin (n + 1) → Ω) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply k).comp measurable_snd

/-- Splitting off the first coordinate is measure preserving for a product measure. -/
theorem measurePreserving_finCons_pi (μ : Fin (n + 1) → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun q : Ω × (Fin n → Ω) => (Fin.cons q.1 q.2 : Fin (n + 1) → Ω))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  have e : (fun j : Fin n => μ j.succ) = fun j => μ (Fin.succAbove 0 j) := by
    funext j; simp
  rw [e]
  convert h using 1
  ext q
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- An integral over `Measure.pi μ` on `Fin (n + 1) → Ω` is an iterated integral over the first
coordinate and the remaining ones. -/
theorem integral_pi_fin_succ (μ : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (h : (Fin (n + 1) → Ω) → ℝ) :
    ∫ x, h x ∂(Measure.pi μ)
      = ∫ p, h (Fin.cons p.1 p.2) ∂((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) := by
  have hmp := measurePreserving_piFinSuccAbove μ 0
  have := hmp.integral_comp'
    (g := fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at this
  rw [this]
  congr 1
  funext p
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove]

end FinCons

section Update

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem measurable_update_prod (i : ι) :
    Measurable fun q : (ι → Ω) × Ω => update q.1 i q.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using measurable_snd
  · simp only [update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

omit [MeasurableSpace Ω] [Fintype ι] in
private theorem preimage_update_prod (s : ι → Set Ω) (i : ι) :
    (fun q : (ι → Ω) × Ω => update q.1 i q.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (update s i Set.univ)) ×ˢ (s i) := by
  ext ⟨x, b⟩
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
  constructor
  · intro h
    refine ⟨fun j => ?_, by simpa using h i⟩
    by_cases hj : j = i
    · subst hj; simp
    · simpa [update_of_ne hj] using h j
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simpa [update_of_ne hj] using h1 j

/-- Replacing coordinate `i` by an independent `μ i`-sample preserves the product measure. -/
theorem measurePreserving_update_prod_pi (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (fun q : (ι → Ω) × Ω => update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update_prod i, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_update_prod i) (MeasurableSet.univ_pi hs),
    preimage_update_prod, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ j (s j)) (Finset.mem_univ i)]
  have : ∏ j ∈ Finset.univ.erase i, μ j (update s i Set.univ j)
      = ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp [mul_comm]

end Update

section FinCard

variable (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω]

/-- Reindexing of a product over a finite type `ι` by `Fin (Fintype.card ι)`. -/
noncomputable def _root_.MeasurableEquiv.piFinCard : (Fin (Fintype.card ι) → Ω) ≃ᵐ (ι → Ω) :=
  MeasurableEquiv.piCongrLeft (fun _ : ι => Ω) (Fintype.equivFin ι).symm

variable {ι Ω}

theorem _root_.MeasurableEquiv.piFinCard_update [DecidableEq ι] (y : Fin (Fintype.card ι) → Ω)
    (j : Fin (Fintype.card ι)) (a : Ω) :
    MeasurableEquiv.piFinCard ι Ω (update y j a)
      = update (MeasurableEquiv.piFinCard ι Ω y) ((Fintype.equivFin ι).symm j) a := by
  funext i
  obtain ⟨k, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
  unfold MeasurableEquiv.piFinCard
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  by_cases hk : k = j
  · subst hk
    simp
  · rw [update_of_ne hk, update_of_ne ((Fintype.equivFin ι).symm.injective.ne hk),
      MeasurableEquiv.piCongrLeft_apply_apply]

theorem measurePreserving_piFinCard (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinCard ι Ω)
      (Measure.pi fun j => μ ((Fintype.equivFin ι).symm j)) (Measure.pi μ) :=
  measurePreserving_piCongrLeft μ (Fintype.equivFin ι).symm

end FinCard

end MeasureTheory
