# McDiarmid's inequality: an explainer

## The idea

Suppose a quantity `f` depends on many independent random inputs `X₁ … Xₙ`, and changing any one input, with the others left alone, moves `f` by at most `cᵢ`. Then `f` stays close to its average. The chance of being `t` away falls off like a bell curve:

    P( |f − E f| ≥ t )  ≤  2 · exp( −2t² / Σ cᵢ² )

Nothing about the distribution of `f` is needed, only the one-input-at-a-time sensitivities `cᵢ`.

## Example

Throw `n` balls at random into `n` bins, and let `f` be the number of empty bins. Moving one ball empties at most one bin and fills at most one, so `cᵢ = 1` and the bound is `2·exp(−2t²/n)`. Typical deviations are of order `√n`, while `f` itself is about `n/e`.

<p align="center"><img src="empty_bins.gif" alt="balls into bins" width="760"></p>

The simulated tails lie under the bound for every `n`, and they line up on one curve when `t` is measured in units of `√n`:

<p align="center"><img src="tail_vs_bound.png" alt="tail vs bound" width="480"></p>

The bound is loose by a constant: the true variance is about `0.10 n`, and the bound corresponds to `0.25 n`.

## The formal statement

In `Mathlib/Probability/Moments/McDiarmid.lean`:

* `HasBoundedDifferences f c`: `|f x − f (update x i a)| ≤ c i` for all `x, i, a`.
* `HasBoundedDifferences.hasSubgaussianMGF`: under `Measure.pi μ`, `f − E f` is sub-Gaussian with variance proxy `(Σ cᵢ²)/4`. The tail bounds follow by the Chernoff method.
* `…measureReal_sub_integral_ge_le`, `…_integral_sub_ge_le`, `…_abs_sub_integral_ge_le`: upper, lower and two-sided tails.
* `…variance_le`: `Var f ≤ (Σ cᵢ²)/4`.

The proof peels off one coordinate at a time. With the others fixed, `f` varies over an interval of length `c₁`, so Hoeffding's lemma bounds its moment generating function. The average over that coordinate is a function of the remaining ones with the same bounded differences, so the argument repeats by induction. The Mathlib pieces it uses are Hoeffding's lemma and the sub-Gaussian API. The new parts are the induction on product measures (`PiFinCons`, the `Fin.cons` decomposition of `Measure.pi`) and the law of total variance on a product (`VarianceProd`, used for the variance bound).

Efron–Stein (`EfronStein`) bounds the variance of a function of independent inputs by the sum of per-input resampling effects.

## References

* W. Hoeffding, "Probability inequalities for sums of bounded random variables", *J. Amer. Statist. Assoc.* 58 (1963).
* J. L. Doob, "Regularity properties of certain families of chance variables", *Trans. Amer. Math. Soc.* 47 (1940). The Doob martingale reveals a function of independent inputs one input at a time.
* K. Azuma, "Weighted sums of certain dependent random variables", *Tôhoku Math. J.* 19 (1967). Applied to the Doob martingale, it gives McDiarmid's inequality.
* C. McDiarmid, "On the method of bounded differences", in *Surveys in Combinatorics 1989*, pp. 148–188.
* M. Talagrand, "Concentration of measure and isoperimetric inequalities in product spaces", *Publ. Math. IHÉS* 81 (1995).

Proofs that avoid martingales also exist, for example the Chernoff-style argument credited to Ying (2004). The induction used here is of that kind.

## Mathlib status

As of 2026-12-28, `Probability/Moments/SubGaussian.lean` on Mathlib master has Hoeffding's lemma, Hoeffding's inequality for sums and Azuma–Hoeffding for sub-Gaussian martingale differences. It has no McDiarmid, bounded-differences or Efron–Stein result.

`python3 -I make_figures.py` regenerates the figures.
