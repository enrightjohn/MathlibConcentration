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

*From memory; verify before quoting.* The lineage:

* **Hoeffding 1963**: tails for sums of independent bounded variables. The `exp(−2t²/Σcᵢ²)` shape comes from here.
* **Azuma 1967**: the same bound for martingales with bounded increments. A function of independent inputs can be revealed one input at a time, making a martingale (a **Doob martingale**), so this applies to non-sums.
* **Shamir–Spencer 1987, Bollobás 1988**: used exactly this martingale trick to show the chromatic number of a random graph is concentrated within about `√n` of its mean. This is the combinatorial motivation.
* **Colin McDiarmid, 1989**, *On the method of bounded differences* (Surveys in Combinatorics, LMS Lecture Notes 141): packaged the trick into one clean, easily checked hypothesis (`cᵢ`), with applications across graph colouring, TSP, and random structures. He is an Oxford combinatorialist and probabilist. The name stuck because the statement is usable without knowing any martingale theory.
* **Efron–Stein 1981** is the variance-only cousin (also in PR 4). **Talagrand 1995** gave sharper, "convex-distance" concentration.

## Why Mathlib lacks it

Findings from Mathlib master (checked today) plus judgement:

* Mathlib has Hoeffding's lemma, Hoeffding's inequality for sums, and Azuma–Hoeffding for sub-Gaussian martingale differences (`Probability/Moments/SubGaussian.lean`). It has no `McDiarmid`, `BoundedDifferences`, or `EfronStein`. The sub-Gaussian file is recent, so the foundation McDiarmid sits on only just arrived.
* The standard proof needs the Doob martingale of `f` on a product space, which means conditional expectation with respect to coordinate sigma-algebras of `Measure.pi`. That plumbing is the painful part and nobody had built it. The route above avoids it using `Fin.cons` product decompositions, and that avoidance is what made a short proof possible.
* Mathlib's probability library is young and grows by whatever contributors need. McDiarmid is a downstream, application-driven result, so it comes after the foundations.

Not independently confirmed: whether someone has an open PR or Zulip thread. Search the Lean Zulip and open Mathlib PRs for "McDiarmid" / "bounded differences" before submitting.

## Where docs like this should live

Recommendation: keep them next to the library under `docs/<topic>/` (this folder). Markdown with relative images renders on GitHub; the GIF animates there. Mathlib itself accepts only Lean module docstrings, so the PR carries a short docstring and this folder carries the pictures and the story. If you later want a browsable site, the same folder can feed mdBook or a GitHub Pages build without moving anything.

`python3 -I make_figures.py` regenerates both figures.
