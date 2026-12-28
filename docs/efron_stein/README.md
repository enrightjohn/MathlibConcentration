# The Efron–Stein inequality: an explainer

## The idea

Let `f` depend on independent random inputs `X₁ … Xₙ`. Resample one input, say `Xᵢ`, from its own distribution and call the result `f⁽ⁱ⁾`. The Efron–Stein inequality says the variance of `f` is at most the sum of how much each single resampling moves it:

    Var f  ≤  ½ · Σᵢ E[ (f − f⁽ⁱ⁾)² ]

McDiarmid's inequality needs a worst-case bound `cᵢ` on how far one input can move `f`. Efron–Stein only needs the average squared move, so it also works when one input could in principle change `f` a lot but usually doesn't.

## Example: the maximum of `n` uniform numbers

Let `f` be the largest of `n` independent uniform numbers on `[0, 1]`. One input can move `f` by almost 1 (replace the maximum by a tiny number), so McDiarmid only gives `Var f ≤ n/4`. But a random resampling rarely touches the maximum at all:

![resampling the max](resample_max.gif)

Each frame resamples one input of the same sample. The maximum moves in only a small fraction of frames, and then usually by a small amount. Over many `n`:

<p align="center"><img src="es_vs_mcdiarmid.png" alt="variance, Efron–Stein bound, McDiarmid bound" width="540"></p>

The simulated Efron–Stein bound stays within a small factor of the true variance, which shrinks like `1/n²`. The McDiarmid bound grows like `n`.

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

`python3 -I make_figures.py` regenerates the figures.
