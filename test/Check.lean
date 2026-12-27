import Mathlib.Probability.Moments.McDiarmid
import Mathlib.Probability.Moments.EfronStein
import Mathlib.Tactic.Linter.Lint
import Batteries.Tactic.Lint
open ProbabilityTheory MeasureTheory
#print axioms HasBoundedDifferences.hasSubgaussianMGF
#print axioms HasBoundedDifferences.measureReal_sub_integral_ge_le
#print axioms HasBoundedDifferences.measureReal_integral_sub_ge_le
#print axioms HasBoundedDifferences.measureReal_abs_sub_integral_ge_le
#print axioms HasBoundedDifferences.variance_le
#print axioms efronStein_pi
#print axioms variance_pi_le_sum_integral_sq_sub_update
#print axioms variance_prod_eq_integral_variance_add
#print axioms variance_prod_eq_half_integral_sq_add
#print axioms measurePreserving_finCons_pi
#print axioms integral_pi_fin_succ
#print axioms measurePreserving_update_prod_pi
#print axioms measurePreserving_piFinCard
#print axioms MeasurableEquiv.piFinCard_update
#lint in ProbabilityTheory
#lint in MeasureTheory

-- smoke test: Fin n instantiation with identical marginals
example {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : (Fin n → Ω) → ℝ) (hf : Measurable f) (c : Fin n → NNReal)
    (hc : HasBoundedDifferences f c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real
        {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => μ)}
      ≤ Real.exp (-2 * t ^ 2 / ∑ i, (c i : ℝ) ^ 2) :=
  hc.measureReal_sub_integral_ge_le _ hf ht
