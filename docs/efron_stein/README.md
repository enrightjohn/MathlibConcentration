# The Efron–Stein inequality: an explainer

## The idea

Let `f` depend on independent random inputs `X₁ … Xₙ`. Fix a point, hold every input except `Xᵢ` where it is, and let `Xᵢ` range over its distribution. The variance of `f` along that line measures how much input `i` alone makes `f` wobble. The Efron–Stein inequality says the total variance of `f` is at most the sum of these wobbles, averaged over where the other inputs sit:

    Var f  ≤  ½ · Σᵢ E[ (f − f⁽ⁱ⁾)² ]

Here `f⁽ⁱ⁾` is `f` with input `i` redrawn from its own distribution and the others kept. For a plain sum of independent inputs the two sides are equal (variance of a sum is the sum of the variances). In general the right side can only be larger, because the effect of several inputs acting together is counted once for each of them.

Example: a cargo plane carries 12 pallets at fixed positions, each with a random weight between 1 and 5 tonnes. `f` is the balance point of the load. One pallet's weight is swept from light to heavy while the other 11 stay fixed. A pallet far from the balance point (the nose) moves it a lot; one near the balance point barely moves it. The bars compare the true variance of `f` with the sum of these per-pallet wiggles (ratio about 1.05: the bound is nearly tight because `f` is close to additive).

<p align="center"><img src="es_cargo.gif" alt="wiggling one pallet's weight at a time" width="760"></p>

A second example, two inputs and `f = input 1 × input 2`: the orange line wiggles input 1 alone, the green line input 2 alone. The stacked bar is the running average of the two wiggles, and the blue bar is the true variance of `f`.

<p align="center"><img src="es_wiggle.gif" alt="wiggling one input at a time" width="760"></p>

## Zoomed in: the shortest tour

Take 60 random points in the square and a near-optimal tour through them. Move one point over the whole square, keeping the other 59 fixed: the tour re-routes, but its length changes by only a percent or two. On the true scale (top curve) nothing moves; the zoomed curve below it shows the wiggle. Efron–Stein adds up this small wiggle over all 60 points to bound the variance of the length, and that is the step used in the BHH proof.

<p align="center"><img src="es_tour_zoom.gif" alt="moving one point changes the tour length only slightly" width="760"></p>

The tour here is a heuristic (best of 16 nearest-neighbour starts, polished by 2-opt and Or-opt), not the exact optimum. The bound is looser than in the cargo example (about 3.6 times the variance), partly because the heuristic's occasional switches between local optima count as extra wiggle. The two bars are estimates from 120 random layouts. Script: `make_tour_zoom.py`.

## The same thing as a recipe

1. Take a sample `X`.
2. Redraw input `i` only, to get a second sample.
3. Record how far `f` moved. Repeat for every input, average the squares, add up, take half.

<p align="center"><img src="es_recipe.png" alt="the Efron–Stein recipe" width="640"></p>

The bottom panels use five inputs. For `f` = sum of the inputs the pieces add up to exactly the variance. For `f` = largest input they add up to somewhat more.

## Where it beats McDiarmid: the maximum of `n` uniform numbers

McDiarmid needs a worst-case bound `cᵢ` on how far one input can move `f`. For the maximum of `n` uniform numbers on `[0, 1]`, one input can move `f` by almost 1, so McDiarmid only gives `Var f ≤ n/4`. But a random redraw rarely touches the maximum at all:

![resampling the max](resample_max.gif)

Each frame redraws one input of the same sample. The maximum moves in only a small fraction of frames, and then usually by a small amount. Over many `n`:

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
