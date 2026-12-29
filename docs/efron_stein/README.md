# The Efron–Stein inequality: an explainer

## The idea

Let `f` depend on independent random inputs `X₁ … Xₙ`. Fix a point, hold every input except `Xᵢ` where it is, and let `Xᵢ` range over its distribution. The variance of `f` along that line measures how much input `i` alone makes `f` wobble. The Efron–Stein inequality says the total variance of `f` is at most the sum of these wobbles, averaged over where the other inputs sit:

    Var f  ≤  ½ · Σᵢ E[ (f − f⁽ⁱ⁾)² ]

Here `f⁽ⁱ⁾` is `f` with input `i` redrawn from its own distribution and the others kept. For a plain sum of independent inputs the two sides are equal (variance of a sum is the sum of the variances). In general the right side can only be larger, because the effect of several inputs acting together is counted once for each of them.

## Example: the shortest tour

Take 60 random points in the square and a near-optimal tour through them. Move one point over the whole square, keeping the other 59 fixed: the tour re-routes, but its length changes by only a percent or two. On the true scale (top curve) nothing moves; the zoomed curve below it shows the wiggle. Efron–Stein adds up this small wiggle over all 60 points to bound the variance of the length, and that is the step used in the BHH proof.

<p align="center"><img src="es_tour_zoom.gif" alt="moving one point changes the tour length only slightly" width="760"></p>

The tour is a heuristic (best of 16 nearest-neighbour starts, polished by 2-opt and Or-opt), not the exact optimum. The sum of wiggles is about 3.6 times the variance, partly because the heuristic's occasional switches between local optima count as extra wiggle. The two bars are estimates from 120 random layouts. `python3 -I make_tour_zoom.py` regenerates the animation.

## The formal statement

In `Mathlib/Probability/Moments/EfronStein.lean`:

* `efronStein_pi`: for `f` measurable and in `L²` of `Measure.pi μ`, `Var f ≤ ½ ∑ i, ∫ (f p.1 − f (update p.1 i (p.2 i)))² ∂(pi μ).prod (pi μ)`. Here `p.1` is the sample and `p.2` an independent copy that supplies the resampled coordinate.
* `variance_pi_le_sum_integral_sq_sub_update`: the same without the factor `½`.
* `efronStein_of_iIndepFun`: the statement for independent random variables `X i` and an independent copy `X' i`.

The proof is by induction on the number of coordinates. The first coordinate is split off with the law of total variance on a product (`variance_prod_eq_half_integral_sq_add` in `VarianceProd.lean`). Jensen's inequality bounds the variance of the partial mean over the first coordinate, and the induction hypothesis handles the rest.

## Where it is used

In the [BHH formalization](https://github.com/enrightjohn/BHH), moving one point changes the shortest tour length only near that point, and nearest-neighbour bounds make the average squared change small. Efron–Stein then gives `Var L_n ≤ C` with `C` independent of `n`, which is what turns convergence of the mean into almost-sure convergence.

## References

* B. Efron and C. Stein, "The jackknife estimate of variance", *Ann. Statist.* 9 (1981).
* S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*, Theorem 3.1.
