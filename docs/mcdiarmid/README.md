# McDiarmid's inequality, in plain English

## The idea

Suppose a quantity `f` depends on many **independent** random inputs `X₁ … Xₙ`, and **no single input matters much**: changing any one of them, leaving the others alone, moves `f` by at most `cᵢ`. Then `f` is almost constant. It lands within a few multiples of `√(Σcᵢ²)` of its average, and the chance of being `t` away falls off like a bell curve:

    P( |f − E f| ≥ t )  ≤  2 · exp( −2t² / Σ cᵢ² )

No formula for the distribution of `f` is needed. You only check the one-input-at-a-time sensitivity.

## Example (the animation)

Throw `n` balls at random into `n` bins; let `f` = number of empty bins. Moving one ball empties at most one bin and fills at most one, so `cᵢ = 1`, and the bound is `2·exp(−2t²/n)`. Deviations of order `√n` are normal. Deviations of order `n` essentially never happen, although `f` itself is of order `n` (about `n/e`).

![balls into bins](empty_bins.gif)

The simulated tails sit under the bound for every `n`, and collapse onto one curve once `t` is measured in units of `√n`:

![tail vs bound](tail_vs_bound.png)

(The bound is loose by a constant: the true variance is about `0.10 n`, the bound's proxy is `0.25 n`. That is normal for McDiarmid; it trades sharpness for needing only `cᵢ`.)

## The formal statement (`MathlibConcentration/Mathlib/Probability/Moments/McDiarmid.lean`)

* `HasBoundedDifferences f c`: `|f x − f (update x i a)| ≤ c i` for all `x, i, a`.
* `HasBoundedDifferences.hasSubgaussianMGF`: under `Measure.pi μ`, `f − E f` is sub-Gaussian with variance proxy `(Σ cᵢ²)/4`. This is the core; the rest follows by Chernoff.
* `…measureReal_sub_integral_ge_le`, `…_integral_sub_ge_le`, `…_abs_sub_integral_ge_le`: upper, lower, and two-sided tails.
* `…variance_le`: `Var f ≤ (Σ cᵢ²)/4`.

How the proof goes: peel off one coordinate at a time. With the others fixed, `f` varies over an interval of length `c₁`, so Hoeffding's lemma controls its moment generating function. The average over that coordinate is itself a function of the remaining ones, with the same bounded differences, so induct. Mathlib already had Hoeffding's lemma and Azuma–Hoeffding; the new part is this induction on product measures (PR 1 is the `Fin.cons` measure-theory it needs; PR 2 is the variance decomposition for the variance bound).

## Who, when, how

Sources: Wikipedia articles on Azuma's, Hoeffding's and McDiarmid's inequalities, the Doob martingale, and Talagrand's concentration inequality (fetched 2026-12-28), which cite the papers below.

* **Hoeffding 1963**, "Probability inequalities for sums of bounded random variables", *J. Amer. Statist. Assoc.* 58: tails for sums of independent bounded variables. The `exp(−2t²/Σcᵢ²)` shape comes from here.
* **Doob 1940** introduced the martingale used to reveal a function of independent inputs one input at a time (the **Doob martingale**), "Regularity properties of certain families of chance variables", *Trans. AMS* 47.
* **Azuma 1967**, "Weighted sums of certain dependent random variables", *Tôhoku Math. J.* 19: the same style of bound for martingales with bounded increments. Applied to the Doob martingale it gives McDiarmid's inequality.
* **McDiarmid 1989**, "On the method of bounded differences", in *Surveys in Combinatorics 1989*, pp. 148–188: the inequality is named for this survey. It packages the argument into one easily checked hypothesis (`cᵢ`).
* **Talagrand 1995**, "Concentration of measure and isoperimetric inequalities in product spaces", *Publ. Math. IHÉS* 81: a different, isoperimetric approach to concentration on product spaces.
* A proof that avoids martingales also exists (Wikipedia credits Ying 2004). So the induction used here follows a known style, not a new one.

The Efron–Stein inequality (PR 4) bounds the variance of a function of independent inputs by the sum of per-input resampling effects.

Not verified, so omitted: the random-graph chromatic-number history, dates and attributions for Efron–Stein, and biographical details of McDiarmid.

## Why Mathlib lacks it

Checked on Mathlib master (2026-12-28): `Probability/Moments/SubGaussian.lean` has Hoeffding's lemma, Hoeffding's inequality for sums, and Azuma–Hoeffding for sub-Gaussian martingale differences. There is no `McDiarmid`, `BoundedDifferences` or `EfronStein`.

I don't know why. A plausible reason is that the textbook proof needs the Doob martingale on a product space, i.e. conditional expectation on coordinate σ-algebras of `Measure.pi`, and the sub-Gaussian foundations are recent. The proof here avoids that by induction with `Fin.cons`. This is speculation, not something I checked with the maintainers.

Not confirmed: whether someone has an open PR or Zulip thread. Search the Lean Zulip and open Mathlib PRs for "McDiarmid" / "bounded differences" before submitting.

## Where docs like this should live

Recommendation: keep them next to the library under `docs/<topic>/` (this folder). Markdown with relative images renders on GitHub; the GIF animates there. Mathlib itself accepts only Lean module docstrings, so the PR carries a short docstring and this folder carries the pictures and the story. If you later want a browsable site, the same folder can feed mdBook or a GitHub Pages build without moving anything.

`python3 -I make_figures.py` regenerates both figures.
