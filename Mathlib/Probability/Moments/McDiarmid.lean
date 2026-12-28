/-
Copyright (c) 2026 John Enright. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Enright, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.PiFinCons
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.VarianceProd

/-!
# McDiarmid's inequality (bounded differences)

Let `μ : ι → Measure Ω` be a finite family of probability measures and `Measure.pi μ` the law of
independent coordinates `X i ∼ μ i`.  A function `f : (ι → Ω) → ℝ` has *`c`-bounded differences*
if changing the single coordinate `i` changes `f` by at most `c i`.  For such a measurable `f`
we prove that `f - 𝔼 f` is sub-Gaussian with variance proxy `(∑ i, c i ^ 2) / 4`, and deduce
McDiarmid's tail bounds and the variance bound `Var f ≤ (∑ i, c i ^ 2) / 4`.

The proof is a direct induction on the number of coordinates (peeling off the first one),
combining Hoeffding's lemma on a slice with the induction hypothesis for the partial mean;
it does not go through martingales.

## Main statements

* `ProbabilityTheory.HasBoundedDifferences`: the bounded-differences property.
* `ProbabilityTheory.HasBoundedDifferences.hasSubgaussianMGF`: `f - 𝔼 f` is sub-Gaussian.
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le`: McDiarmid's inequality
  `ℙ (f - 𝔼 f ≥ t) ≤ exp (-2 t ^ 2 / ∑ i, c i ^ 2)`; the lower tail and the two-sided bound
  are `measureReal_integral_sub_ge_le` and `measureReal_abs_sub_integral_ge_le`.
* `ProbabilityTheory.HasBoundedDifferences.variance_le`: `Var f ≤ (∑ i, c i ^ 2) / 4`.
* The `_of_iIndepFun` variants of the above, for `f (X ·)` with `X : ι → Ω' → Ω` independent
  random variables.

## References

* {cite "mcdiarmid1989"}[C. McDiarmid, *On the method of bounded differences*, 1989]
* {cite "boucheron2013"}[S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*,
  Theorem 6.2]
-/

@[expose] public section

open MeasureTheory Function Real
open scoped MeasureTheory NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

section Aux

omit [MeasurableSpace Ω] in
/-- An oscillation bound `|h a - h b| ≤ c₀` confines `h` to an interval of length `c₀`. -/
private theorem exists_forall_mem_Icc_of_abs_sub_le [Nonempty Ω] {h : Ω → ℝ} {c₀ : ℝ}
    (hb : ∀ a b, |h a - h b| ≤ c₀) : ∃ m, ∀ a, h a ∈ Set.Icc m (m + c₀) := by
  obtain ⟨a₀⟩ := ‹Nonempty Ω›
  have hbdd : BddBelow (Set.range h) := ⟨h a₀ - c₀, by
    rintro _ ⟨a, rfl⟩
    linarith [(abs_le.1 (hb a₀ a)).2]⟩
  refine ⟨⨅ a, h a, fun a => ⟨ciInf_le hbdd a, ?_⟩⟩
  have : h a - c₀ ≤ ⨅ a, h a := le_ciInf fun b => by linarith [(abs_le.1 (hb a b)).2]
  linarith

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M) :
    Integrable h ν :=
  Integrable.of_bound hh.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
    simpa using hM x)

private theorem integrable_exp_mul_sub_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {h : α → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (t k : ℝ) : Integrable (fun x => exp (t * (h x - k))) ν := by
  refine Integrable.of_bound (by fun_prop) (exp (|t| * (M + |k|)))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith [abs_sub (h x) k, hM x]

/-- **Hoeffding's lemma** on one slice: if `h` oscillates by at most `c₀`, then
`𝔼 exp (t (h - 𝔼 h)) ≤ exp ((c₀ / 2) ^ 2 t ^ 2 / 2)`. -/
private theorem integral_exp_mul_sub_integral_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Measurable h) {c₀ : ℝ≥0} (hb : ∀ a b, |h a - h b| ≤ c₀) (t : ℝ) :
    ∫ a, exp (t * (h a - ∫ b, h b ∂μ)) ∂μ ≤ exp ((c₀ / 2) ^ 2 * t ^ 2 / 2) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨m, hm⟩ := exists_forall_mem_Icc_of_abs_sub_le hb
  have h1 := (hasSubgaussianMGF_of_mem_Icc (μ := μ) hh.aemeasurable
    (Filter.Eventually.of_forall hm)).mgf_le t
  have h2 : ‖m + c₀ - m‖₊ = c₀ := by
    rw [show m + (c₀ : ℝ) - m = c₀ by ring]
    ext
    simp
  rw [h2] at h1
  simpa [mgf] using h1

end Aux

/-! ### Bounded differences -/

section BoundedDifferences

variable {ι : Type*} [DecidableEq ι]

/-- `f : (ι → Ω) → ℝ` has `c`-bounded differences if changing only the coordinate `i` changes
`f` by at most `c i`. -/
def HasBoundedDifferences (f : (ι → Ω) → ℝ) (c : ι → ℝ≥0) : Prop :=
  ∀ (i : ι) (x : ι → Ω) (a : Ω), |f x - f (update x i a)| ≤ c i

omit [MeasurableSpace Ω] in
theorem HasBoundedDifferences.abs_sub_le [Fintype ι] {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (x y : ι → Ω) : |f x - f y| ≤ ∑ i, (c i : ℝ) := by
  have key : ∀ s : Finset ι,
      |f x - f fun i => if i ∈ s then y i else x i| ≤ ∑ i ∈ s, (c i : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : (fun i => if i ∈ insert j s then y i else x i)
          = update (fun i => if i ∈ s then y i else x i) j (y j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [Finset.sum_insert hj, h1]
      have h2 := hc j (fun i => if i ∈ s then y i else x i) (y j)
      calc _ = |(f x - f fun i => if i ∈ s then y i else x i) +
            (f (fun i => if i ∈ s then y i else x i) -
              f (update (fun i => if i ∈ s then y i else x i) j (y j)))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  simpa using key Finset.univ

omit [MeasurableSpace Ω] in
theorem HasBoundedDifferences.exists_abs_le [Finite ι] {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) : ∃ M, ∀ x, |f x| ≤ M := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty (ι → Ω) with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (h.false x).elim⟩
  · refine ⟨|f x₀| + ∑ i, (c i : ℝ), fun x => ?_⟩
    linarith [hc.abs_sub_le x x₀, abs_sub_abs_le_abs_sub (f x) (f x₀)]

end BoundedDifferences

/-! ### Peeling off the first coordinate -/

section Peel

variable {n : ℕ}

/-- The partial mean over the first coordinate of a function with bounded differences has the
remaining bounded differences. -/
private theorem HasBoundedDifferences.partialMean_finCons (μ₀ : Measure Ω)
    [IsProbabilityMeasure μ₀] {f : (Fin (n + 1) → Ω) → ℝ} {c : Fin (n + 1) → ℝ≥0}
    (hf : Measurable f) (hc : HasBoundedDifferences f c) :
    HasBoundedDifferences
      (partialMean μ₀ fun q : Ω × (Fin n → Ω) => f (Fin.cons q.1 q.2)) fun j => c j.succ := by
  obtain ⟨M, hM⟩ := hc.exists_abs_le
  have hmeas : ∀ y : Fin n → Ω, Measurable fun a => f (Fin.cons a y : Fin (n + 1) → Ω) :=
    fun y => hf.comp (measurable_finCons_prod.comp (measurable_id.prodMk measurable_const))
  intro j y b
  have i1 := integrable_of_abs_le (ν := μ₀) (hmeas y) fun a => hM _
  have i2 := integrable_of_abs_le (ν := μ₀) (hmeas (update y j b)) fun a => hM _
  simp only [partialMean]
  rw [← integral_sub i1 i2]
  have h := norm_integral_le_of_norm_le_const (μ := μ₀)
    (f := fun a => f (Fin.cons a y : Fin (n + 1) → Ω) - f (Fin.cons a (update y j b)))
    (C := (c j.succ : ℝ)) (ae_of_all _ fun a => by
      rw [Fin.cons_update, Real.norm_eq_abs]
      exact hc j.succ (Fin.cons a y) b)
  simpa using h

end Peel

/-! ### Sub-Gaussian bound on a product -/

section Prod

variable {Y : Type*} [MeasurableSpace Y]

/-- If every slice `F (·, y)` and the partial mean of `F` satisfy a Hoeffding-type MGF bound, then
so does `F` on the product. -/
private theorem integral_exp_mul_sub_integral_prod_le {μ : Measure Ω} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : Ω × Y → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ q, |F q| ≤ M) {a b : ℝ}
    (hslice : ∀ y t, ∫ x, exp (t * (F (x, y) - partialMean μ F y)) ∂μ ≤ exp (a * t ^ 2 / 2))
    (hA : ∀ t, ∫ y, exp (t * (partialMean μ F y - ∫ z, partialMean μ F z ∂ν)) ∂ν
      ≤ exp (b * t ^ 2 / 2)) (t : ℝ) :
    ∫ q, exp (t * (F q - ∫ r, F r ∂(μ.prod ν))) ∂(μ.prod ν) ≤ exp ((a + b) * t ^ 2 / 2) := by
  have hint : ∫ r, F r ∂(μ.prod ν) = ∫ y, partialMean μ F y ∂ν :=
    integral_prod_symm F (integrable_of_abs_le hF hM)
  have hAbd : ∀ y, |partialMean μ F y| ≤ M := fun y => by
    simpa [partialMean] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => F (x, y)) (C := M) (ae_of_all _ fun x => by simpa using hM (x, y))
  have hAmeas : Measurable (partialMean μ F) := measurable_partialMean hF
  have hi : Integrable (fun q => exp (t * (F q - ∫ y, partialMean μ F y ∂ν))) (μ.prod ν) :=
    integrable_exp_mul_sub_of_abs_le hF hM t _
  rw [hint, integral_prod_symm _ hi]
  calc ∫ y, ∫ x, exp (t * (F (x, y) - ∫ z, partialMean μ F z ∂ν)) ∂μ ∂ν
      ≤ ∫ y, exp (a * t ^ 2 / 2) *
          exp (t * (partialMean μ F y - ∫ z, partialMean μ F z ∂ν)) ∂ν := by
        refine integral_mono hi.integral_prod_right
          ((integrable_exp_mul_sub_of_abs_le hAmeas hAbd t _).const_mul _) fun y => ?_
        have e : ∫ x, exp (t * (F (x, y) - ∫ z, partialMean μ F z ∂ν)) ∂μ
            = exp (t * (partialMean μ F y - ∫ z, partialMean μ F z ∂ν)) *
              ∫ x, exp (t * (F (x, y) - partialMean μ F y)) ∂μ := by
          rw [← integral_const_mul]
          congr 1
          funext x
          rw [← exp_add]
          congr 1
          ring
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_right (hslice y t) (exp_nonneg _)
    _ = exp (a * t ^ 2 / 2) *
          ∫ y, exp (t * (partialMean μ F y - ∫ z, partialMean μ F z ∂ν)) ∂ν :=
        integral_const_mul _ _
    _ ≤ exp (a * t ^ 2 / 2) * exp (b * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hA t) (exp_nonneg _)
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

end Prod

/-! ### The case `ι = Fin n` -/

section Fin

variable {n : ℕ}

private theorem integral_exp_mul_sub_integral_pi_fin_le :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0), Measurable f → HasBoundedDifferences f c →
      ∀ t : ℝ, ∫ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ)
        ≤ exp ((∑ i, (c i : ℝ) ^ 2 / 4) * t ^ 2 / 2) := by
  intro n
  induction n with
  | zero =>
    intro μ _ f c hf hc t
    have hx : ∀ x, ∫ y, f y ∂(Measure.pi μ) = f x := fun x => by
      have : f = fun _ => f x := funext fun y => by congr 1; exact Subsingleton.elim _ _
      rw [this]
      simp
    have h1 : ∀ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) = 1 := fun x => by
      rw [hx x]
      simp
    simp [h1]
  | succ n ih =>
    intro μ _ f c hf hc t
    set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
    have hF : Measurable F := hf.comp measurable_finCons_prod
    obtain ⟨M, hM⟩ := hc.exists_abs_le
    have hIH := ih (fun j => μ j.succ) (partialMean (μ 0) F) (fun j => c j.succ)
      (measurable_partialMean hF) (hc.partialMean_finCons (μ 0) hf)
    have hstep := integral_exp_mul_sub_integral_prod_le (μ := μ 0)
      (ν := Measure.pi fun j : Fin n => μ j.succ) hF (fun q => hM _) (a := (c 0 / 2) ^ 2)
      (b := ∑ j : Fin n, (c j.succ : ℝ) ^ 2 / 4)
      (fun y t => integral_exp_mul_sub_integral_le (μ 0) (hF.comp measurable_prodMk_right)
        (c₀ := c 0) (fun a b => by simpa [hFdef, Fin.update_cons_zero] using hc 0 (Fin.cons a y) b)
        t) hIH t
    rw [integral_pi_fin_succ μ (fun x => exp (t * (f x - ∫ y, f y ∂(Measure.pi μ)))),
      integral_pi_fin_succ μ f]
    convert hstep using 3
    rw [Fin.sum_univ_succ]
    ring

end Fin

/-! ### The case of a general finite index type -/

section Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem HasBoundedDifferences.comp_piFinCard {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) :
    HasBoundedDifferences (f ∘ MeasurableEquiv.piFinCard ι Ω)
      fun j => c ((Fintype.equivFin ι).symm j) := by
  intro j y a
  simpa [Function.comp, MeasurableEquiv.piFinCard_update] using
    hc ((Fintype.equivFin ι).symm j) (MeasurableEquiv.piFinCard ι Ω y) a

/-- **McDiarmid's inequality, sub-Gaussian form**: if `f` has `c`-bounded differences and the
coordinates are independent, then `f - 𝔼 f` is sub-Gaussian with variance proxy
`(∑ i, c i ^ 2) / 4`. -/
theorem HasBoundedDifferences.hasSubgaussianMGF {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hf : Measurable f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(Measure.pi μ)) ((∑ i, c i ^ 2) / 4)
      (Measure.pi μ) := by
  obtain ⟨M, hM⟩ := hc.exists_abs_le
  refine ⟨fun t => integrable_exp_mul_sub_of_abs_le hf hM t _, fun t => ?_⟩
  have hmp := measurePreserving_piFinCard μ
  have hg : Measurable (f ∘ MeasurableEquiv.piFinCard ι Ω) :=
    hf.comp (MeasurableEquiv.piFinCard ι Ω).measurable
  have key := integral_exp_mul_sub_integral_pi_fin_le _
    (fun j => μ ((Fintype.equivFin ι).symm j)) (f ∘ MeasurableEquiv.piFinCard ι Ω) _ hg
    hc.comp_piFinCard t
  have hsum : ∑ j, (c ((Fintype.equivFin ι).symm j) : ℝ) ^ 2 / 4 = ∑ i, (c i : ℝ) ^ 2 / 4 :=
    (Fintype.equivFin ι).symm.sum_comp fun i => (c i : ℝ) ^ 2 / 4
  have hE : ∫ y, (f ∘ MeasurableEquiv.piFinCard ι Ω) y
        ∂(Measure.pi fun j => μ ((Fintype.equivFin ι).symm j))
      = ∫ x, f x ∂(Measure.pi μ) := hmp.integral_comp' (g := f)
  rw [hsum, hE] at key
  have hk : ∫ x, exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ)
      = ∫ y, exp (t * ((f ∘ MeasurableEquiv.piFinCard ι Ω) y - ∫ x, f x ∂(Measure.pi μ)))
        ∂(Measure.pi fun j => μ ((Fintype.equivFin ι).symm j)) :=
    (hmp.integral_comp' (g := fun x => exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))))).symm
  simp only [mgf]
  rw [hk]
  convert key using 2
  push_cast
  simp [Finset.sum_div]

section Tails

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {X : Ω' → ℝ} {s : ℝ≥0}

private theorem neg_sq_div_eq (s : ℝ≥0) (t : ℝ) :
    -t ^ 2 / (2 * ((s / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 / s := by
  rcases eq_or_ne s 0 with rfl | h
  · simp
  · have : (s : ℝ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp
    ring

private theorem measureReal_ge_le_of_hasSubgaussianMGF
    (h : HasSubgaussianMGF X (s / 4) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ X x} ≤ exp (-2 * t ^ 2 / s) :=
  (neg_sq_div_eq s t ▸ h.measure_ge_le ht :)

private theorem measureReal_abs_ge_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (h : HasSubgaussianMGF X (s / 4) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {x | t ≤ |X x|} ≤ 2 * exp (-2 * t ^ 2 / s) := by
  have hu := measureReal_ge_le_of_hasSubgaussianMGF h ht
  have hl := measureReal_ge_le_of_hasSubgaussianMGF (X := -X) h.neg ht
  calc P.real {x | t ≤ |X x|}
      ≤ P.real ({x | t ≤ X x} ∪ {x | t ≤ (-X) x}) := by
        refine measureReal_mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        rcases le_abs'.1 hx with h | h
        · exact Or.inr (by simp only [Pi.neg_apply]; linarith)
        · exact Or.inl h
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end Tails

/-- **McDiarmid's inequality** (upper tail): for independent coordinates and `f` with
`c`-bounded differences, `ℙ (f - 𝔼 f ≥ t) ≤ exp (-2 t ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂(Measure.pi μ)}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using measureReal_ge_le_of_hasSubgaussianMGF (hc.hasSubgaussianMGF μ hf) ht

/-- **McDiarmid's inequality** (lower tail):
`ℙ (𝔼 f - f ≥ t) ≤ exp (-2 t ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_integral_sub_ge_le {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ ∫ y, f y ∂(Measure.pi μ) - f x}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using measureReal_ge_le_of_hasSubgaussianMGF (hc.hasSubgaussianMGF μ hf).neg ht

/-- **McDiarmid's inequality** (two-sided):
`ℙ (|f - 𝔼 f| ≥ t) ≤ 2 exp (-2 t ^ 2 / ∑ i, c i ^ 2)`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le {f : (ι → Ω) → ℝ}
    {c : ι → ℝ≥0} (hc : HasBoundedDifferences f c) (μ : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂(Measure.pi μ)|}
      ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using measureReal_abs_ge_le_of_hasSubgaussianMGF (hc.hasSubgaussianMGF μ hf) ht

/-! ### Variance bound -/

section Variance

variable {n : ℕ}

/-- With no coordinates the law is a Dirac mass and the variance vanishes. -/
private theorem variance_pi_zero_le (μ : Fin 0 → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin 0 → Ω) → ℝ) (c : Fin 0 → ℝ≥0) (hf : Measurable f) (hc : HasBoundedDifferences f c) :
    variance f (Measure.pi μ) ≤ ∑ i, (c i : ℝ) ^ 2 / 4 := by
  obtain ⟨M, hM⟩ := hc.exists_abs_le
  have hL : MemLp f 2 (Measure.pi μ) :=
    memLp_of_bounded (a := -M) (b := M) (Filter.Eventually.of_forall fun x =>
      abs_le.1 (hM x)) hf.aestronglyMeasurable 2
  have hx : ∀ x, ∫ y, f y ∂(Measure.pi μ) = f x := fun x => by
    have : f = fun _ => f x := funext fun y => by congr 1; exact Subsingleton.elim _ _
    rw [this]
    simp
  have e2 : ∫ y, (f ^ 2) y ∂(Measure.pi μ) = f (fun i => i.elim0) ^ 2 := by
    have : (f ^ 2) = fun _ => f (fun i => i.elim0) ^ 2 :=
      funext fun y => by
        simp [Pi.pow_apply, show y = (fun i => i.elim0) from Subsingleton.elim _ _]
    rw [this]
    simp
  rw [variance_eq_sub hL, e2, hx (fun i => i.elim0)]
  simp

/-- Popoviciu on a slice: if `a ↦ F (a, y)` has oscillation at most `c`, its variance is at most
`(c / 2) ^ 2`. -/
private theorem variance_slice_le {Y : Type*} [MeasurableSpace Y] (μ₀ : Measure Ω)
    [IsProbabilityMeasure μ₀] {F : Ω × Y → ℝ} (hF : Measurable F) {c : ℝ≥0}
    (hosc : ∀ y a b, |F (a, y) - F (b, y)| ≤ c) (y : Y) :
    variance (fun a => F (a, y)) μ₀ ≤ ((c : ℝ) / 2) ^ 2 := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ₀
  obtain ⟨m, hm⟩ := exists_forall_mem_Icc_of_abs_sub_le (c₀ := (c : ℝ))
    (h := fun a => F (a, y)) fun a b => hosc y a b
  simpa using variance_le_sq_of_bounded (μ := μ₀) (X := fun a => F (a, y)) (a := m)
    (b := m + c) (Filter.Eventually.of_forall hm)
    (hF.comp measurable_prodMk_right).aemeasurable

private theorem variance_pi_fin_le :
    ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (f : (Fin n → Ω) → ℝ) (c : Fin n → ℝ≥0), Measurable f → HasBoundedDifferences f c →
      variance f (Measure.pi μ) ≤ ∑ i, (c i : ℝ) ^ 2 / 4 := by
  intro n
  induction n with
  | zero => exact fun μ _ f c hf hc => variance_pi_zero_le μ f c hf hc
  | succ n ih =>
    intro μ _ f c hf hc
    set F : Ω × (Fin n → Ω) → ℝ := fun q => f (Fin.cons q.1 q.2) with hFdef
    have hF : Measurable F := hf.comp measurable_finCons_prod
    obtain ⟨M, hM⟩ := hc.exists_abs_le
    have hFL : MemLp F 2 ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) :=
      memLp_of_bounded (a := -M) (b := M) (Filter.Eventually.of_forall fun x =>
        abs_le.1 (hM _)) hF.aestronglyMeasurable 2
    have hvar : variance f (Measure.pi μ)
        = variance F ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) :=
      ((measurePreserving_finCons_pi μ).variance_fun_comp hf.aemeasurable).symm
    have hIH := ih (fun j => μ j.succ) (partialMean (μ 0) F) (fun j => c j.succ)
      (measurable_partialMean hF) (hc.partialMean_finCons (μ 0) hf)
    have hslice := variance_slice_le (μ 0) hF (c := c 0) fun y a b => by
      simpa [hFdef, Fin.update_cons_zero] using hc 0 (Fin.cons a y) b
    have hInt : ∫ y, variance (fun a => F (a, y)) (μ 0) ∂(Measure.pi fun j : Fin n => μ j.succ)
        ≤ (c 0 / 2) ^ 2 :=
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => variance_nonneg _ _)
        (integrable_const ((c 0 / 2 : ℝ) ^ 2)) (Filter.Eventually.of_forall hslice)).trans
        (by simp)
    rw [hvar, variance_prod_eq_integral_variance_add hF hFL, Fin.sum_univ_succ]
    have : ((c 0 : ℝ) / 2) ^ 2 = (c 0 : ℝ) ^ 2 / 4 := by ring
    linarith

end Variance

/-- **Variance bound under bounded differences** (a consequence of the law of total variance and
Popoviciu's inequality on each slice): `Var f ≤ (∑ i, c i ^ 2) / 4`. -/
theorem HasBoundedDifferences.variance_le {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hf : Measurable f) :
    variance f (Measure.pi μ) ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  have hmp := measurePreserving_piFinCard μ
  have key := variance_pi_fin_le _ (fun j => μ ((Fintype.equivFin ι).symm j))
    (f ∘ MeasurableEquiv.piFinCard ι Ω) _ (hf.comp (MeasurableEquiv.piFinCard ι Ω).measurable)
    hc.comp_piFinCard
  have hsum : ∑ j, (c ((Fintype.equivFin ι).symm j) : ℝ) ^ 2 / 4 = ∑ i, (c i : ℝ) ^ 2 / 4 :=
    (Fintype.equivFin ι).symm.sum_comp fun i => (c i : ℝ) ^ 2 / 4
  have hv : variance (f ∘ MeasurableEquiv.piFinCard ι Ω)
        (Measure.pi fun j => μ ((Fintype.equivFin ι).symm j))
      = variance f (Measure.pi μ) := hmp.variance_fun_comp hf.aemeasurable
  rw [hsum, hv] at key
  simpa [Finset.sum_div] using key

section RandomVariables

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {X : ι → Ω' → Ω}

/-- **McDiarmid's inequality for independent random variables**: if `X i` are independent random
variables and `f` has `c`-bounded differences, then `f (X ·) - 𝔼 f (X ·)` is sub-Gaussian with
variance proxy `(∑ i, c i ^ 2) / 4`. -/
theorem HasBoundedDifferences.hasSubgaussianMGF_of_iIndepFun {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hf : Measurable f) :
    HasSubgaussianMGF (fun ω => f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P)
      ((∑ i, c i ^ 2) / 4) P := by
  have hY : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have hmap : P.map (fun ω i => X i ω) = Measure.pi fun i => P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 ‹_›
  have h := hc.hasSubgaussianMGF (fun i => P.map (X i)) hf
  rw [← hmap] at h
  have hint : ∫ ω', f (fun i => X i ω') ∂P = ∫ y, f y ∂(P.map fun ω i => X i ω) :=
    (integral_map hY.aemeasurable hf.aestronglyMeasurable).symm
  simpa [hint, Function.comp_def] using h.of_map hY.aemeasurable

/-- McDiarmid's inequality (upper tail) for independent random variables. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_of_iIndepFun
    {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0} (hc : HasBoundedDifferences f c)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P}
      ≤ exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using measureReal_ge_le_of_hasSubgaussianMGF
    (hc.hasSubgaussianMGF_of_iIndepFun (P := P) (X := X) hX hind hf) ht

/-- McDiarmid's inequality (two-sided) for independent random variables. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_of_iIndepFun
    {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0} (hc : HasBoundedDifferences f c)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P|}
      ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  simpa using measureReal_abs_ge_le_of_hasSubgaussianMGF
    (hc.hasSubgaussianMGF_of_iIndepFun (P := P) (X := X) hX hind hf) ht

/-- Variance bound under bounded differences for independent random variables. -/
theorem HasBoundedDifferences.variance_le_of_iIndepFun {f : (ι → Ω) → ℝ} {c : ι → ℝ≥0}
    (hc : HasBoundedDifferences f c) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hf : Measurable f) :
    variance (fun ω => f (fun i => X i ω)) P ≤ (∑ i, (c i : ℝ) ^ 2) / 4 := by
  have hY : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have hmap : P.map (fun ω i => X i ω) = Measure.pi fun i => P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).1 hind
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 ‹_›
  have h := hc.variance_le (fun i => P.map (X i)) hf
  rw [← hmap, variance_map hf.aemeasurable hY.aemeasurable] at h
  simpa [Function.comp_def] using h

end RandomVariables

end Fintype

end ProbabilityTheory
