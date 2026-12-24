/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import LMLExplore.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import Statlib.ForMathlib.InformationTheory.KullbackLeibler.Bernoulli
public import Statlib.ForMathlib.InformationTheory.KullbackLeibler.ChainRule
public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.InformationTheory.KullbackLeibler.Variational
import Mathlib.Analysis.Complex.ExponentialBounds
import LMLExplore.Analysis.Calculus.MeanValue
import LMLExplore.Analysis.MeanInequalities
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Statlib.Divergence.KullbackLeibler.Basic

/-!
# The binary relative entropy

The binary relative entropy `d(p, q)` is the Kullback–Leibler divergence between the Bernoulli
laws of means `p` and `q`. For `p, q ∈ [0, 1]` it is
`d(p, q) = p log (p / q) + (1 - p) log ((1 - p) / (1 - q))`, with the conventions `0 log 0 = 0`
and `d(p, q) = ∞` when `q ∈ {0, 1}` and `p ≠ q`. It is the rate function of the Chernoff bounds
for `[0, 1]`-valued random variables, and the quantity in the KL-UCB index and in the
Lai–Robbins lower bound for Bernoulli bandits.

We define `klBer p q : ℝ≥0∞` as `klDiv` of the two Bernoulli laws on `{0, 1} ⊆ ℝ`, so that it
takes the value `∞` exactly where `d(p, q)` does. The real-valued closed form above is Statlib's
`InformationTheory.klBerReal p q`, whose basic API (`klBerReal_apply`, `klBerReal_self`,
`klBerReal_one_left`, `klBerReal_one_sub`, `klBerReal_eq_neg_binEntropy_sub`) comes from Statlib
too. For `p, q ∈ [0, 1]`, the two agree wherever `klBer p q` is finite.

The upper confidence level `U(p, c)` is the largest `q ∈ [p, 1]` with `d(p, q) ≤ c`: evaluated at
an empirical mean `p` and an exploration level `c` divided by a number of samples, it is the index
of the KL-UCB algorithm, and the Chernoff bounds in relative-entropy form control the probability
that it lies below the true mean. Symmetrically, the lower confidence level `L(p, c)` is the
smallest `q ∈ [0, p]` with `d(p, q) ≤ c`; together they are the confidence bounds of KL-LUCB.

## Main definitions

* `LMLExplore.klBer p q`: the binary relative entropy in `ℝ≥0∞`, the arguments being clamped to
  `[0, 1]`.
* `LMLExplore.klUpper p c`: the upper confidence level `U(p, c) = max {q ∈ [p, 1] | d(p, q) ≤ c}`
  of the KL-UCB algorithm, for `c : ℝ≥0∞`.
* `LMLExplore.klLower p c`: the lower confidence level `L(p, c) = min {q ∈ [0, p] | d(p, q) ≤ c}`,
  the reflection `1 - U(1 - p, c)`.

## Main statements

* `LMLExplore.klDiv_bernoulliMeasure`: `D(Ber(x, y, p), Ber(x, y, q)) = klBer p q` for any two
  distinct points `x ≠ y` of a measurable space with measurable singletons.
* `LMLExplore.klBer_measureReal_le_klDiv`: the data processing inequality
  `d(μ s, ν s) ≤ KL(μ ‖ ν)` for probability measures `μ`, `ν` and a measurable set `s`.
* `LMLExplore.klBer_integral_le_klDiv`: the data processing inequality
  `d(∫ x ∂μ, ∫ x ∂ν) ≤ KL(μ ‖ ν)` for probability measures `μ`, `ν` on `[0, 1]`.
* `LMLExplore.klBer_ne_top_iff`: for `p, q ∈ [0, 1]`, `klBer p q` is finite if and only if
  `q = 0 → p = 0` and `q = 1 → p = 1`.
* `LMLExplore.klBer_eq_ofReal_klBerReal`, `LMLExplore.toReal_klBer`,
  `LMLExplore.coe_klBer_eq_klBerReal`: for `p, q ∈ [0, 1]`, where it is finite, `klBer p q` is
  given by the closed form `klBerReal p q`.
* `LMLExplore.klBer_eq_zero_iff`: for `p, q ∈ [0, 1]`, `klBer p q = 0` if and only if `p = q`.
  `LMLExplore.klBerReal_eq_zero_iff` is its real-valued form for `q ∈ (0, 1)`.
* `LMLExplore.klBer_one_sub_one_sub`: `d(1 - p, 1 - q) = d(p, q)`, the `ℝ≥0∞`-valued form of
  `InformationTheory.klBerReal_one_sub`.
* `LMLExplore.ofReal_two_mul_sq_le_klBer`, `LMLExplore.two_mul_sq_le_klBerReal`: Pinsker's
  inequality `2 (p - q)² ≤ d(p, q)` for `p, q ∈ [0, 1]`.
* `LMLExplore.klBer_le_ofReal_sq_sub_div`, `LMLExplore.klBerReal_le_sq_sub_div`: the reverse
  bound `d(p, q) ≤ (p - q)² / (q (1 - q))` for `p ∈ [0, 1]` and `q ∈ (0, 1)`.
  `LMLExplore.klBer_one_div_two_one_div_two_add_le` is the case `p = 1 / 2`, `q = 1 / 2 + x`.
* `LMLExplore.klBerReal_one_div_two_add_le`: the reverse bound near `1 / 2`,
  `d(1 / 2 + x, 1 / 2) ≤ 2 x² + 8 x⁴ / 3` for `8 x² ≤ 1`, matching Pinsker's inequality to second
  order.
* `LMLExplore.klBer_one_sub_mul_add_div_two_le`: `d(p, (1 - t) p + t / 2) ≤ t` for `p ∈ [0, 1]`
  and `t ∈ (0, 1]`.
* `LMLExplore.pow_mul_one_sub_pow_le_div_pow_mul_div_pow`: the maximum likelihood of `k` ones and
  `m` zeros among the Bernoulli laws is `(k / n) ^ k (m / n) ^ m`, and
  `LMLExplore.mul_klBerReal_div_eq_log`: `n d(k / n, p)` is the log-likelihood ratio of the
  maximum likelihood against the Bernoulli law of mean `p`.
* `LMLExplore.exp_mul_klBerReal_div_one_div_two`,
  `LMLExplore.one_add_pow_mul_one_sub_pow_le_exp_mul_klBerReal`: for `n = k + m`,
  `exp (n d(k / n, 1 / 2)) = 2 ^ n (k / n) ^ k (m / n) ^ m`, and it bounds the gain
  `(1 + β) ^ k (1 - β) ^ m` of every fraction `β ∈ [-1, 1]` in the coin-betting game.
* `LMLExplore.continuousOn_klBer`: `d` is continuous on `[0, 1] × (0, 1)`, and
  `LMLExplore.continuous_klBer_left`: for `q ∈ (0, 1)`, `p ↦ d(p, q)` is continuous on `ℝ`.
* `LMLExplore.tendsto_klBer_nhdsGT`: for `p ∈ [0, 1]`, `q ↦ d(p, q)` is right-continuous on
  `[p, 1)`.
* `LMLExplore.strictMonoOn_klBer`, `LMLExplore.strictAntiOn_klBer`: for `p ∈ [0, 1]`,
  `q ↦ d(p, q)` is strictly increasing on `[p, 1]` and strictly decreasing on `[0, p]`;
  `LMLExplore.klBer_le_max` is the resulting quasi-convexity in `q`.
* `LMLExplore.antitoneOn_klBer_left`: `p ↦ d(p, q)` is antitone on `(-∞, q]`.
* `LMLExplore.klBer_le_klBer`: `d(p', q') ≤ d(p, q)` for `q ≤ q' ≤ p' ≤ p`.
* `LMLExplore.klBer_add_klBer_le`: the three-point inequality `d(p, q) + d(q, r) ≤ d(p, r)` for
  `p ≤ q ≤ r`.
* `LMLExplore.klBer_mul_add_mul_le`, `LMLExplore.convexOn_klBer`,
  `LMLExplore.convexOn_klBerReal`: `d` is jointly convex on `[0, 1] × [0, 1]`, with values in
  `ℝ≥0∞`, and `klBerReal` on `[0, 1] × (0, 1)`.
* `LMLExplore.strictConvexOn_klBerReal_left`, `LMLExplore.strictConvexOn_klBerReal`: `d` is
  strictly convex in each argument, `p ↦ d(p, q)` on `[0, 1]` for `q ∈ (0, 1)` and `q ↦ d(p, q)`
  on `(0, 1)` for `p ∈ [0, 1]` [LS, Lemma 10.2].
* `LMLExplore.lowerSemicontinuous_klBer`, `LMLExplore.measurable_klBer`: `d` is jointly lower
  semicontinuous and measurable.
* `LMLExplore.klBerReal_one_sub_right`, `LMLExplore.klBer_one_sub_right`:
  `d(p, 1 - p) = (1 - 2p) log ((1 - p) / p)` for `p ∈ (0, 1)`;
  `LMLExplore.klBer_one_sub_right_eq_top`: `d(p, 1 - p) = ∞` otherwise.
* `LMLExplore.mul_klBerReal_div_one_div_two`: `n d(k / n, 1 / 2) = k log (2 k / n) +
  (n - k) log (2 (n - k) / n)`, the exponent of the probability of a word with `k` heads among `n`
  fair coin tosses against its maximum likelihood.
* `LMLExplore.log_one_div_le_klBerReal`, `LMLExplore.ofReal_log_one_div_le_klBer`: the bound
  `log (1 / (2.4 p)) ≤ d(p, 1 - p)`, which turns the lower bounds of fixed-confidence
  identification stated with `d(δ, 1 - δ)` into bounds in `log (1 / δ)`;
  `LMLExplore.tendsto_klBer_one_sub_right_nhdsGT_zero`: so `d(p, 1 - p) → ∞` as `p → 0⁺`, and
  `LMLExplore.eventually_mul_log_one_div_lt_klBerReal`: `c log (1 / p) < d(p, 1 - p)` for small
  `p > 0` and every `c < 1`.
* `LMLExplore.mul_ofReal_log_le_of_mul_klBer_le`: a bound `X d(δ, 1 - δ) ≤ E` for `δ ≤ 1 / 2`
  gives `X log (1 / (c δ)) ≤ E` for every `δ` and `c ≥ 2.4`.
* `LMLExplore.mul_neg_log_le_klBerReal_add_log_two`,
  `LMLExplore.ofReal_mul_neg_log_le_klBer_add_log_two`: the bound
  `p log (1 / q) ≤ d(p, q) + log 2`, by which the change of measure bounds the probability of an
  event that is likely under one law and unlikely under the other.
* `LMLExplore.exists_eventually_mul_log_le_of_klBerReal_le`: if `0 ≤ r`, `p < 1`, `0 < C` and
  `c r < 1 - p`, there is `η ∈ (0, 1 / 2]` such that `d(1 - η, C n ^ (p - 1)) ≤ X r` implies
  `c log n ≤ X`, for every large `n` and every `X`.
* `LMLExplore.tendsto_klBerReal_nhdsGT_zero`, `LMLExplore.tendsto_klBerReal_nhdsLT_one`:
  `d(p, q) → ∞` as `q → 0⁺` for `p ∈ (0, 1]`, and as `q → 1⁻` for `p ∈ [0, 1)`.
* `LMLExplore.mul_klFun_div_le_klBerReal`: the bound `q klFun (p / q) ≤ d(p, q)` for `p ≤ 1`,
  `q ≠ 0` and `q < 1`, of the order of `q` when `p / q` stays away from `1`
  [D23, proof of Theorem 10].
* `LMLExplore.klBer_ne_zero_of_klBer_eq`: if `d(z, a) = d(z, b)` for distinct `a, b ∈ [0, 1]`,
  then `d(z, a) ≠ 0`.
* `LMLExplore.le_klUpper_iff`: for `q ∈ [p, 1]`, `q ≤ U(p, c)` if and only if `d(p, q) ≤ c`;
  `LMLExplore.klUpper_mem_Icc` and `LMLExplore.klBer_klUpper_le` say that the maximum is attained.
* `LMLExplore.le_klUpper_iff_of_le_one`: for `p ≤ 1` and every real `r`, `r ≤ U(p, c)` if and only
  if `r ≤ p`, or `r ≤ 1` and `d(p, r) ≤ c`; `LMLExplore.le_or_klBer_le_of_le_klUpper` is the
  forward direction for every real `p`.
* `LMLExplore.le_klBer_of_klUpper_le`: for `p ∈ [0, 1]` and `q < 1`, `U(p, c) ≤ q` implies
  `c ≤ d(p, q)`.
* `LMLExplore.klUpper_mono`, `LMLExplore.measurable_klUpper`: `U` is monotone in both arguments
  and jointly measurable.
* `LMLExplore.klUpper_le_min`: `U(p, c) ≤ min 1 (p + √(c / 2))`, by Pinsker's inequality.
* `LMLExplore.klUpper_zero`, `LMLExplore.klUpper_one_left`, `LMLExplore.tendsto_klUpper_nhds_top`:
  `U(p, 0) = p`, `U(1, c) = 1` and `U(p, c) → 1` as `c → ∞`.
* `LMLExplore.klBer_zero_left`, `LMLExplore.klUpper_zero_left`: `d(0, q) = -log (1 - q)` for
  `q < 1`, and `U(0, c) = 1 - exp (-c)` for finite `c`.
* `LMLExplore.klLower_le_iff`: for `q ∈ [0, p]`, `L(p, c) ≤ q` if and only if `d(p, q) ≤ c`;
  `LMLExplore.klLower_mem_Icc` and `LMLExplore.klBer_klLower_le` say that the minimum is attained.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Definition 10.1, Lemma 10.2, Algorithm 8 and Theorem 14.1.
* A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
  COLT 2011, for the upper confidence level `U(p, c)`.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Math. Oper. Res. 44 (2019), for the data processing inequalities
  `d(μ s, ν s) ≤ KL(μ ‖ ν)` and `d(∫ x ∂μ, ∫ x ∂ν) ≤ KL(μ ‖ ν)` (their fundamental inequality).
* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), for the bound `d(δ, 1 - δ) ≥ log (1 / (2.4 δ))`.
* [D23] R. Degenne, *On the existence of a complexity in fixed budget bandit identification*,
  COLT 2023, arXiv:2303.09468v2, proof of Theorem 10, for the bound `q klFun (p / q) ≤ d(p, q)`.
  `LMLExplore.mul_klFun_div_le_klBerReal` and `LMLExplore.klBer_ne_zero_of_klBer_eq` are adapted
  from the formalization Degenne2023Existence (`github.com/RemyDegenne/Degenne2023Existence`, file
  `Degenne2023Existence/ForLMLExplore/InformationTheory/KullbackLeibler/Bernoulli.lean`).
* The derivative, monotonicity and quasi-convexity proofs are adapted from the formalization in
  the LMLPapers project
  (`LMLPapers/LeanMachineLearning/ForMathlib/InformationTheory/KullbackLeibler/Bernoulli.lean`).
* The generalization of `klDiv_bernoulliMeasure` to two distinct points and its proof are adapted
  from the formalization in the RemyDegenne/Essakine2026Tight project
  (`Essakine2026Tight/ForLMLExplore/InformationTheory/KullbackLeibler/Bernoulli.lean`, commit
  73a8c16c).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real unitInterval Filter Topology
open scoped ENNReal NNReal

namespace LMLExplore

/-- The **binary relative entropy** `d(p, q)`: the Kullback–Leibler divergence between the
Bernoulli laws on `{0, 1} ⊆ ℝ` with means `p` and `q`, the arguments being first clamped to
`[0, 1]` by `Set.projIcc`. For `p, q ∈ [0, 1]` it is
`p log (p / q) + (1 - p) log ((1 - p) / (1 - q))` when this is finite, and `∞` when `q ∈ {0, 1}`
and `p ≠ q`. -/
noncomputable def klBer (p q : ℝ) : ℝ≥0∞ :=
  klDiv Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one p)
    Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one q)

variable {p q : ℝ}

/-- The relative entropy between two Bernoulli laws on two distinct points `x ≠ y` of a measurable
space with measurable singletons is the binary relative entropy of their parameters. The laws on
`{1, 0} ⊆ ℝ`, by which `klBer` is defined, are the case `x = 1`, `y = 0`. -/
@[simp]
theorem klDiv_bernoulliMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x y : X} (hxy : x ≠ y) (p q : I) :
    klDiv Ber(x, y, p) Ber(x, y, q) = klBer p q := by
  classical
  have h10 : klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) = klBer p q := by simp [klBer]
  -- `Ber(x, y, ·)` and `Ber(1, 0, ·)` are images of each other by measurable maps.
  have hf : Measurable fun z : X ↦ if z = x then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have hg : Measurable fun r : ℝ ↦ if r = 1 then x else y :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hfB (r : I) :
      Ber(x, y, r).map (fun z ↦ if z = x then (1 : ℝ) else 0) = Ber((1 : ℝ), 0, r) := by
    rw [map_bernoulliMeasure' x y hf]
    simp [hxy.symm]
  have hgB (r : I) : Ber((1 : ℝ), 0, r).map (fun r ↦ if r = 1 then x else y) = Ber(x, y, r) := by
    rw [map_bernoulliMeasure' _ _ hg]
    simp
  refine le_antisymm ?_ ?_
  · calc klDiv Ber(x, y, p) Ber(x, y, q)
        = klDiv (Ber((1 : ℝ), 0, p).map fun r ↦ if r = 1 then x else y)
            (Ber((1 : ℝ), 0, q).map fun r ↦ if r = 1 then x else y) := by rw [hgB, hgB]
      _ ≤ klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) := klDiv_map_le _ _ hg
      _ = klBer p q := h10
  · calc klBer p q = klDiv Ber((1 : ℝ), 0, p) Ber((1 : ℝ), 0, q) := h10.symm
      _ = klDiv (Ber(x, y, p).map fun z ↦ if z = x then (1 : ℝ) else 0)
            (Ber(x, y, q).map fun z ↦ if z = x then (1 : ℝ) else 0) := by rw [hfB, hfB]
      _ ≤ klDiv Ber(x, y, p) Ber(x, y, q) := klDiv_map_le _ _ hf

theorem klBer_def (p q : ℝ) :
    klBer p q = klDiv Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one p)
      Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one q) := by
  rw [klBer]

/-- On `[0, 1]`, `klBer p q` is the relative entropy of the Bernoulli laws of parameters `p`
and `q`. -/
theorem klBer_of_mem_Icc (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    klBer p q = klDiv Ber((1 : ℝ), 0, ⟨p, hp⟩) Ber((1 : ℝ), 0, ⟨q, hq⟩) := by
  rw [klBer_def, Set.projIcc_of_mem _ hp, Set.projIcc_of_mem _ hq]

/-- **Data processing inequality** for the binary relative entropy: for probability measures `μ`
and `ν` and a measurable set `s`, `d(μ s, ν s) ≤ KL(μ ‖ ν)`. No absolute continuity is assumed: the
inequality holds in `ℝ≥0∞`. -/
theorem klBer_measureReal_le_klDiv {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    klBer (μ.real s) (ν.real s) ≤ klDiv μ ν := by
  -- The indicator of `s` has the Bernoulli laws of parameters `μ s` and `ν s`.
  have hμ := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := μ) hs.nullMeasurableSet
  have hν := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) (P := ν) hs.nullMeasurableSet
  calc klBer (μ.real s) (ν.real s)
      = klDiv (μ.map (s.indicator 1)) (ν.map (s.indicator 1)) := by
        rw [hμ.map_eq, hν.map_eq, klDiv_bernoulliMeasure one_ne_zero]
    _ ≤ klDiv μ ν := klDiv_map_le μ ν (measurable_const.indicator hs)

/-- **Data processing inequality** for laws on `[0, 1]`: for probability measures `μ` and `ν` on
`ℝ` supported on `[0, 1]`, the binary relative entropy of their means is at most their relative
entropy, `d(∫ x ∂μ, ∫ x ∂ν) ≤ KL(μ ‖ ν)`. This is the fundamental inequality of Garivier, Ménard
and Stoltz (2019). -/
theorem klBer_integral_le_klDiv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 1) :
    klBer μ[id] ν[id] ≤ klDiv μ ν := by
  -- `bernoulliKernel` maps `μ` and `ν` to the Bernoulli laws of their means.
  calc klBer μ[id] ν[id] = klDiv (bernoulliKernel ∘ₘ μ) (bernoulliKernel ∘ₘ ν) := by
        rw [klBer_def, bernoulliKernel_comp hμ, bernoulliKernel_comp hν]
    _ ≤ klDiv μ ν := klDiv_comp_right_le μ ν bernoulliKernel

@[simp]
theorem klBer_self (p : ℝ) : klBer p p = 0 := by
  rw [klBer_def, klDiv_self]

/-- For `p, q ∈ [0, 1]`, `klBer p q` is finite if and only if `p` vanishes when `q` does and
`p = 1` when `q = 1`. -/
theorem klBer_ne_top_iff (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    klBer p q ≠ ∞ ↔ (q = 0 → p = 0) ∧ (q = 1 → p = 1) := by
  rw [klBer_of_mem_Icc hp hq, klDiv_ne_top_iff,
    and_iff_left (integrable_bernoulliMeasure _ _ _ _),
    bernoulliMeasure_absolutelyContinuous_iff one_ne_zero]
  simp [← Subtype.coe_inj]

/-- For `p, q ∈ [0, 1]`, `klBer p q = ∞` exactly when `q ∈ {0, 1}` and `p ≠ q`. -/
theorem klBer_eq_top_iff (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    klBer p q = ∞ ↔ q = 0 ∧ p ≠ 0 ∨ q = 1 ∧ p ≠ 1 := by
  rw [← not_iff_not, ← ne_eq, klBer_ne_top_iff hp hq]
  tauto

/-- The binary relative entropy is finite when the second argument lies in `(0, 1)`. -/
theorem klBer_ne_top (hq : q ∈ Set.Ioo 0 1) : klBer p q ≠ ∞ := by
  rw [klBer_def, Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hq)]
  exact klDiv_ne_top_iff.2 ⟨bernoulliMeasure_absolutelyContinuous_of_imp
    (fun h ↦ absurd (congrArg Subtype.val h) hq.1.ne')
    (fun h ↦ absurd (congrArg Subtype.val h) hq.2.ne), integrable_bernoulliMeasure _ _ _ _⟩

/-- For `p, q ∈ [0, 1]`, where it is finite, the real part of `klBer p q` is the closed form
`klBerReal p q = p log (p / q) + (1 - p) log ((1 - p) / (1 - q))`. -/
theorem toReal_klBer (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (h : klBer p q ≠ ∞) :
    (klBer p q).toReal = klBerReal p q := by
  obtain ⟨h0, h1⟩ := (klBer_ne_top_iff hp hq).1 h
  rw [klBer_of_mem_Icc hp hq] at h ⊢
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  rw [toReal_klDiv hac hint, integral_bernoulliMeasure]
  simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul, klBerReal_apply]
  congr 1
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp [h0 rfl]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ _
      (by simpa [← Subtype.coe_inj] using hq0) (measure_ne_top _ _)]
    simp
  · rcases eq_or_ne q 1 with rfl | hq1
    · simp [h1 rfl]
    have hν : Ber((1 : ℝ), 0, ⟨q, hq⟩) {0} ≠ 0 := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by norm_num) rfl,
        Ne, ENNReal.coe_eq_zero, unitInterval.toNNReal_eq_zero, symm_eq_zero]
      exact fun h ↦ hq1 (congrArg Subtype.val h)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ _ hν (measure_ne_top _ _)]
    simp

/-- **Closed form of the binary relative entropy**: for `p, q ∈ [0, 1]`, where it is finite,
`klBer p q` is `p log (p / q) + (1 - p) log ((1 - p) / (1 - q))`. -/
theorem klBer_eq_ofReal_klBerReal (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : klBer p q ≠ ∞) : klBer p q = ENNReal.ofReal (klBerReal p q) := by
  rw [← toReal_klBer hp hq h, ENNReal.ofReal_toReal h]

/-- **Pinsker's inequality** for Bernoulli laws: `2 (p - q)² ≤ d(p, q)` for `p, q ∈ [0, 1]`. -/
theorem ofReal_two_mul_sq_le_klBer (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ENNReal.ofReal (2 * (p - q) ^ 2) ≤ klBer p q := by
  have h := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := Ber((1 : ℝ), 0, ⟨p, hp⟩))
    (ν := Ber((1 : ℝ), 0, ⟨q, hq⟩)) (measurableSet_singleton 1)
  rwa [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
      (by norm_num), bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
      (by norm_num), ← klBer_of_mem_Icc hp hq] at h

/-- **Pinsker's inequality** for the real-valued binary relative entropy: for `p, q ∈ [0, 1]`, where
`klBer p q` is finite, `2 (p - q)² ≤ klBerReal p q`. -/
theorem two_mul_sq_le_klBerReal (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : klBer p q ≠ ∞) : 2 * (p - q) ^ 2 ≤ klBerReal p q := by
  rw [← toReal_klBer hp hq h]
  exact (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_two_mul_sq_le_klBer hp hq)

/-- For `p, q ∈ [0, 1]`, the real-valued binary relative entropy is nonnegative where `klBer p q`
is finite. -/
theorem klBerReal_nonneg_of_klBer_ne_top (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : klBer p q ≠ ∞) :
    0 ≤ klBerReal p q :=
  (by positivity : (0 : ℝ) ≤ 2 * (p - q) ^ 2).trans (two_mul_sq_le_klBerReal hp hq h)

/-- For `p, q ∈ [0, 1]`, where it is finite, `klBer p q`, as an extended real, is the closed form
`klBerReal p q`. -/
theorem coe_klBer_eq_klBerReal (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : klBer p q ≠ ∞) : (klBer p q : EReal) = klBerReal p q := by
  rw [klBer_eq_ofReal_klBerReal hp hq h, EReal.coe_ennreal_ofReal,
    max_eq_left (klBerReal_nonneg_of_klBer_ne_top hp hq h)]

/-- On `[0, 1]`, the binary relative entropy vanishes only on the diagonal. -/
theorem klBer_eq_zero_iff (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    klBer p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klBer_self p⟩
  have := ofReal_two_mul_sq_le_klBer hp hq
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  nlinarith [sq_nonneg (p - q)]

/-- For `p ∈ [0, 1]` and `q ∈ (0, 1)`, the real-valued binary relative entropy vanishes only at
`p = q`. With `LMLExplore.klBerReal_nonneg_of_klBer_ne_top`, `q` is the unique minimizer of
`p ↦ d(p, q)` on `[0, 1]` and, for `p ∈ (0, 1)`, `p` is the unique minimizer of `q ↦ d(p, q)` on
`(0, 1)` [LS, Lemma 10.2]. -/
theorem klBerReal_eq_zero_iff (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    klBerReal p q = 0 ↔ p = q := by
  rw [← toReal_klBer hp (Set.Ioo_subset_Icc_self hq) (klBer_ne_top hq),
    ENNReal.toReal_eq_zero_iff, or_iff_left (klBer_ne_top hq),
    klBer_eq_zero_iff hp (Set.Ioo_subset_Icc_self hq)]

/-- The binary relative entropy is at most the `χ²`-divergence of the two Bernoulli laws:
for `p ∈ [0, 1]` and `q ∈ (0, 1)`, `klBerReal p q ≤ (p - q)² / (q (1 - q))`. -/
theorem klBerReal_le_sq_sub_div (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    klBerReal p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a * log (a / b) ≤ a * (a / b - 1) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) ha.le
  have hq' : 0 < 1 - q := sub_pos.2 hq.2
  calc klBerReal p q ≤ p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) :=
        add_le_add (key hp.1 hq.1) (key (sub_nonneg.2 hp.2) hq')
    _ = (p - q) ^ 2 / (q * (1 - q)) := by
        have := hq.1.ne'
        have := hq'.ne'
        field_simp
        ring

/-- The binary relative entropy is at most the `χ²`-divergence of the two Bernoulli laws:
for `p ∈ [0, 1]` and `q ∈ (0, 1)`, `d(p, q) ≤ (p - q)² / (q (1 - q))`. -/
theorem klBer_le_ofReal_sq_sub_div (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    klBer p q ≤ ENNReal.ofReal ((p - q) ^ 2 / (q * (1 - q))) := by
  rw [klBer_eq_ofReal_klBerReal hp (Set.Ioo_subset_Icc_self hq) (klBer_ne_top hq)]
  exact ENNReal.ofReal_le_ofReal (klBerReal_le_sq_sub_div hp hq)

/-- For `-1 / 2 < x < 1 / 2`, `d(1 / 2, 1 / 2 + x) ≤ x² / ((1 / 2 + x) (1 / 2 - x))`. -/
theorem klBer_one_div_two_one_div_two_add_le {x : ℝ} (hx : x ∈ Set.Ioo (-(1 / 2)) (1 / 2)) :
    klBer (1 / 2) (1 / 2 + x) ≤ ENNReal.ofReal (x ^ 2 / ((1 / 2 + x) * (1 / 2 - x))) := by
  refine (klBer_le_ofReal_sq_sub_div (by norm_num)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_eq ?_
  congr 2 <;> ring

section NearOneHalf

open Set

/-- The derivative of `y ↦ (1 / 2 + y) * log (1 + 2 y) + (1 / 2 - y) * log (1 - 2 y)`, which is
`klBerReal (1 / 2 + y) (1 / 2)`. -/
private lemma hasDerivAt_mul_log_add_mul_log {y : ℝ} (h1 : 0 < 1 + 2 * y) (h2 : 0 < 1 - 2 * y) :
    HasDerivAt (fun y ↦ (1 / 2 + y) * log (1 + 2 * y) + (1 / 2 - y) * log (1 - 2 * y))
      (log (1 + 2 * y) - log (1 - 2 * y)) y := by
  have hc : HasDerivAt (fun y : ℝ ↦ 1 / 2 + y) 1 y := (hasDerivAt_id' y).const_add _
  have hd : HasDerivAt (fun y : ℝ ↦ 1 / 2 - y) (-1) y := (hasDerivAt_id' y).const_sub _
  have h := (hc.mul (hasDerivAt_log_one_add_mul h1.ne')).add
    (hd.mul (hasDerivAt_log_one_sub_mul h2.ne'))
  convert h using 1
  field_simp
  ring

/-- **The binary relative entropy to `1 / 2` near `1 / 2`**: for `8 x² ≤ 1`,
`klBerReal (1 / 2 + x) (1 / 2) ≤ 2 x² + 8 x⁴ / 3`. The leading term `2 x²` is that of Pinsker's
inequality `two_mul_sq_le_klBerReal`, so the two bounds match to second order. -/
theorem klBerReal_one_div_two_add_le {x : ℝ} (hx : 8 * x ^ 2 ≤ 1) :
    klBerReal (1 / 2 + x) (1 / 2) ≤ 2 * x ^ 2 + 8 / 3 * x ^ 4 := by
  -- by symmetry, `x ≥ 0`
  wlog hx0 : 0 ≤ x generalizing x
  · have h := this (x := -x) (by simpa using hx) (by linarith)
    rw [← klBerReal_one_sub, show 1 - (1 / 2 + -x) = 1 / 2 + x by ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, neg_sq, (by decide : Even 4).neg_pow] at h
    exact h
  -- `2 y ^ 2 + 8 y ^ 4 / 3 - klBerReal (1 / 2 + y) (1 / 2)` vanishes at `0` and is monotone on
  -- `[0, x]`, since its derivative is nonnegative there
  have hd : ∀ y ∈ Icc 0 x, HasDerivAt (fun y ↦ 2 * y ^ 2 + 8 / 3 * y ^ 4 -
      ((1 / 2 + y) * log (1 + 2 * y) + (1 / 2 - y) * log (1 - 2 * y)))
        (4 * y + 32 / 3 * y ^ 3 - (log (1 + 2 * y) - log (1 - 2 * y))) y := fun y hy ↦ by
    have h := (((hasDerivAt_pow 2 y).const_mul 2).add ((hasDerivAt_pow 4 y).const_mul
      (8 / 3))).sub (hasDerivAt_mul_log_add_mul_log (by linarith [hy.1])
        (by nlinarith [hy.2]))
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := LMLExplore.apply_le_apply_of_hasDerivAt_of_nonneg_of_nonpos (x := 0) (x₀ := x)
    (fun y hy ↦ (hd y (by rwa [uIcc_of_le hx0] at hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (Ioo_subset_Icc_self (by rwa [min_eq_left hx0, max_eq_right hx0] at hy)))
    (fun y hy ↦ sub_nonneg.2
      (log_one_add_two_mul_sub_log_one_sub_two_mul_le (by nlinarith [hy.1, hy.2]) hy.1.le))
    (fun y hy ↦ absurd (hy.1.trans hy.2) hx0.not_gt)
  have hg : klBerReal (1 / 2 + x) (1 / 2) =
      (1 / 2 + x) * log (1 + 2 * x) + (1 / 2 - x) * log (1 - 2 * x) := by
    rw [klBerReal_apply]
    congr 2 <;> ring_nf
  norm_num at h
  linarith

end NearOneHalf

/-- Moving `p ∈ [0, 1]` a fraction `t ∈ (0, 1]` of the way to `1 / 2` lands in `(0, 1)`. -/
theorem one_sub_mul_add_div_two_mem_Ioo {t : ℝ} (hp : p ∈ Set.Icc 0 1) (ht : t ∈ Set.Ioc 0 1) :
    (1 - t) * p + t / 2 ∈ Set.Ioo 0 1 :=
  ⟨by nlinarith [hp.1, ht.1, ht.2], by nlinarith [hp.2, ht.1, ht.2]⟩

/-- Moving `p ∈ [0, 1]` a fraction `t ∈ (0, 1]` of the way to `1 / 2` costs at most `t` in binary
relative entropy: `d(p, (1 - t) p + t / 2) ≤ t`, by the `χ²` bound `klBer_le_ofReal_sq_sub_div`. -/
theorem klBer_one_sub_mul_add_div_two_le {t : ℝ} (hp : p ∈ Set.Icc 0 1) (ht : t ∈ Set.Ioc 0 1) :
    klBer p ((1 - t) * p + t / 2) ≤ ENNReal.ofReal t := by
  have hq := one_sub_mul_add_div_two_mem_Ioo hp ht
  have hq0 : t / 2 ≤ (1 - t) * p + t / 2 := by nlinarith [hp.1, ht.2]
  have hq1 : t / 2 ≤ 1 - ((1 - t) * p + t / 2) := by nlinarith [hp.2, ht.2]
  refine (klBer_le_ofReal_sq_sub_div hp hq).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < ((1 - t) * p + t / 2) * (1 - ((1 - t) * p + t / 2)) :=
    mul_pos hq.1 (sub_pos.2 hq.2)
  rw [div_le_iff₀ hpos]
  have h1 := mul_nonneg (sub_nonneg.2 hq0) (sub_nonneg.2 hq1)
  have h2 : (p - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hp.1, hp.2]
  nlinarith [ht.1, ht.2]

/-- Clamping the arguments to `[0, 1]` does not change the binary relative entropy. -/
@[simp]
theorem klBer_projIcc (p q : ℝ) :
    klBer (Set.projIcc 0 1 zero_le_one p) (Set.projIcc 0 1 zero_le_one q) = klBer p q := by
  simp only [klBer_def, Set.projIcc_val]

/-- The relative entropy from the Dirac mass at `0` to the Bernoulli law of mean `q < 1` is
`d(0, q) = -log (1 - q)`. For `q < 0`, both sides vanish: `q` is clamped to `0`. -/
theorem klBer_zero_left (hq : q < 1) : klBer 0 q = ENNReal.ofReal (-log (1 - q)) := by
  rcases lt_or_ge q 0 with hq0 | hq0
  · rw [← klBer_projIcc, Set.projIcc_of_le_left _ hq0.le, Set.projIcc_left, klBer_self,
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 (log_nonneg (by linarith)))]
  rw [klBer_eq_ofReal_klBerReal ⟨le_rfl, zero_le_one⟩ ⟨hq0, hq.le⟩
    ((klBer_ne_top_iff ⟨le_rfl, zero_le_one⟩ ⟨hq0, hq.le⟩).2 ⟨fun _ ↦ rfl, fun h ↦ (hq.ne h).elim⟩),
    klBerReal_zero_left]

/-- If the binary relative entropies `d(z, a)` and `d(z, b)` to two distinct points
`a, b ∈ [0, 1]` are equal, they do not vanish: `d(z, ·)` vanishes on `[0, 1]` only at the clamp
of `z` to `[0, 1]`. -/
theorem klBer_ne_zero_of_klBer_eq {z a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hab : a ≠ b) (h : klBer z a = klBer z b) : klBer z a ≠ 0 := by
  have key {c : ℝ} (hc : c ∈ Set.Icc 0 1) (h0 : klBer z c = 0) :
      (Set.projIcc 0 1 zero_le_one z : ℝ) = c := by
    rw [← klBer_projIcc, Set.projIcc_of_mem zero_le_one hc] at h0
    exact (klBer_eq_zero_iff (Set.projIcc 0 1 zero_le_one z).property hc).1 h0
  exact fun h0 ↦ hab ((key ha h0).symm.trans (key hb (h ▸ h0)))

/-- The binary relative entropy is invariant under exchanging the roles of the two outcomes:
`d(1 - p, 1 - q) = d(p, q)`. -/
@[simp]
theorem klBer_one_sub_one_sub (p q : ℝ) : klBer (1 - p) (1 - q) = klBer p q := by
  have h (r : I) : Ber((1 : ℝ), 0, σ r) = Ber((1 : ℝ), 0, r).map (1 - ·) := by
    rw [map_bernoulliMeasure, bernoulliMeasure_swap]
    simp
  rw [klBer_def, klBer_def, ← symm_projIcc, ← symm_projIcc, h, h]
  exact klDiv_map_measurableEmbedding _ _ (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding

/-! ### The maximum likelihood of a Bernoulli sample -/

/-- The frequency factor `(k / n) ^ k` of the maximum likelihood is positive for `n > 0`, including
for `k = 0`. -/
private lemma div_pow_self_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < ((k : ℝ) / n) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · positivity

/-- The maximum likelihood `(k / n) ^ k (m / n) ^ m` of a Bernoulli sample of `n > 0` observations
is positive. -/
theorem div_pow_mul_div_pow_pos (k m : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m :=
  mul_pos (div_pow_self_pos k hn) (div_pow_self_pos m hn)

/-- The log-likelihood ratio of the maximum likelihood against the Bernoulli law of mean
`p ∈ (0, 1)`, for a sequence of `n = k + m ≥ 1` observations with `k` ones and `m` zeros:
`n d(k / n, p) = log ((k / n) ^ k (m / n) ^ m / (p ^ k (1 - p) ^ m))`. -/
theorem mul_klBerReal_div_eq_log {k m n : ℕ} (hkm : k + m = n) (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) :
    (n : ℝ) * klBerReal (k / n) p =
      log (((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m / (p ^ k * (1 - p) ^ m)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkm' : (k : ℝ) + m = n := by exact_mod_cast hkm
  have h1 : 1 - (k : ℝ) / n = m / n := by
    field_simp
    linarith
  have hk : ((k : ℝ) / n / p) ^ k ≠ 0 := by
    rw [div_pow]
    exact (div_pos (div_pow_self_pos k hn) (pow_pos hp.1 _)).ne'
  have hm : ((m : ℝ) / n / (1 - p)) ^ m ≠ 0 := by
    rw [div_pow]
    exact (div_pos (div_pow_self_pos m hn) (pow_pos (sub_pos.2 hp.2) _)).ne'
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, log_mul hk hm]
  simp only [log_pow, klBerReal_apply, h1]
  field_simp

/-- The maximum likelihood of a Bernoulli sample: `u ^ k (1 - u) ^ m ≤ (k / n) ^ k (m / n) ^ m`
for every `u ∈ [0, 1]` and `n = k + m`. -/
theorem pow_mul_one_sub_pow_le_div_pow_mul_div_pow {k m n : ℕ} (hkm : k + m = n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    u ^ k * (1 - u) ^ m ≤ ((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m := by
  subst hkm
  have h := Real.prod_rpow_le_prod_div_sum_rpow Finset.univ (x := ![(k : ℝ), m])
    (u := ![u, 1 - u]) (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two, hu.1, hu.2])
    (by simp)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, rpow_natCast] at h
  push_cast
  exact h

/-- The maximum likelihood of a sample of `n = k + m` observations with `k` ones and `m` zeros
against its probability `1 / 2 ^ n` under a fair coin:
`exp (n d(k / n, 1 / 2)) = 2 ^ n (k / n) ^ k (m / n) ^ m`. -/
theorem exp_mul_klBerReal_div_one_div_two {k m n : ℕ} (hkm : k + m = n) :
    exp (n * klBerReal (k / n) (1 / 2)) = 2 ^ n * (((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp
  rw [mul_klBerReal_div_eq_log hkm hn ⟨by norm_num, by norm_num⟩,
    exp_log (div_pos (div_pow_mul_div_pow_pos k m hn) (by positivity)),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, hkm, one_div, inv_pow, div_inv_eq_mul,
    mul_comm]

/-- **The gain of a constant fraction**: `(1 + β) ^ k (1 - β) ^ m ≤ exp (n d(k / n, 1 / 2))` for
`β ∈ [-1, 1]` and `n = k + m`. It is the wealth factor of betting the fraction `β` of the wealth on
`k` winning and `m` losing rounds of a coin-betting game at even odds; by
`exp_mul_klBerReal_div_one_div_two`, equality holds at `β = (k - m) / n`. -/
theorem one_add_pow_mul_one_sub_pow_le_exp_mul_klBerReal {k m n : ℕ} (hkm : k + m = n) {β : ℝ}
    (hβ : |β| ≤ 1) : (1 + β) ^ k * (1 - β) ^ m ≤ exp (n * klBerReal (k / n) (1 / 2)) := by
  have hu : (1 + β) / 2 ∈ Set.Icc 0 1 := by
    constructor <;> linarith [abs_le.1 hβ]
  have h := pow_mul_one_sub_pow_le_div_pow_mul_div_pow hkm hu
  rw [exp_mul_klBerReal_div_one_div_two hkm]
  calc (1 + β) ^ k * (1 - β) ^ m = 2 ^ n * (((1 + β) / 2) ^ k * (1 - (1 + β) / 2) ^ m) := by
        rw [show 1 - (1 + β) / 2 = (1 - β) / 2 by ring, div_pow, div_pow, ← hkm, pow_add]
        field_simp
    _ ≤ 2 ^ n * (((k : ℝ) / n) ^ k * ((m : ℝ) / n) ^ m) := by gcongr

/-! ### Continuity and monotonicity -/

/-- The real-valued binary relative entropy is jointly continuous on `ℝ × (0, 1)`. -/
theorem continuousOn_klBerReal :
    ContinuousOn (Function.uncurry klBerReal) (Set.univ ×ˢ Set.Ioo 0 1) := by
  have hlog : ContinuousOn (fun x : ℝ × ℝ ↦ log x.2) (Set.univ ×ˢ Set.Ioo 0 1) :=
    continuous_snd.continuousOn.log fun x hx ↦ hx.2.1.ne'
  have hlog' : ContinuousOn (fun x : ℝ × ℝ ↦ log (1 - x.2)) (Set.univ ×ˢ Set.Ioo 0 1) :=
    (continuous_const.sub continuous_snd).continuousOn.log fun x hx ↦ (sub_pos.2 hx.2.2).ne'
  refine ContinuousOn.congr (f := fun x : ℝ × ℝ ↦
      -binEntropy x.1 - (x.1 * log x.2 + (1 - x.1) * log (1 - x.2))) ?_
    fun x hx ↦ (klBerReal_eq_neg_binEntropy_sub hx.2.1.ne' hx.2.2.ne).trans (sub_sub _ _ _)
  exact (binEntropy_continuous.comp continuous_fst).neg.continuousOn.sub
    ((continuous_fst.continuousOn.mul hlog).add
      ((continuous_const.sub continuous_fst).continuousOn.mul hlog'))

/-- The binary relative entropy is jointly continuous on `[0, 1] × (0, 1)`. -/
theorem continuousOn_klBer :
    ContinuousOn (Function.uncurry klBer) (Set.Icc 0 1 ×ˢ Set.Ioo 0 1) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_klBerReal.mono
    (Set.prod_mono (Set.subset_univ _) subset_rfl))).congr fun x hx ↦ ?_
  exact klBer_eq_ofReal_klBerReal hx.1 (Set.Ioo_subset_Icc_self hx.2) (klBer_ne_top hx.2)

/-- For `q ∈ (0, 1)`, the binary relative entropy `p ↦ d(p, q)` is continuous on `ℝ`: it is
invariant under clamping `p` to `[0, 1]`, where it is continuous. -/
theorem continuous_klBer_left (hq : q ∈ Set.Ioo 0 1) : Continuous fun p ↦ klBer p q := by
  have h : (fun p ↦ klBer p q) =
      fun p ↦ Function.uncurry klBer ((Set.projIcc 0 1 zero_le_one p : ℝ), q) := by
    ext p
    rw [Function.uncurry_apply_pair, ← klBer_projIcc p q,
      Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hq)]
  rw [h]
  exact continuousOn_klBer.comp_continuous
    ((continuous_subtypeVal.comp continuous_projIcc).prodMk continuous_const)
    fun p ↦ ⟨(Set.projIcc 0 1 zero_le_one p).property, hq⟩

/-- For `p ∈ [0, 1]`, the binary relative entropy `d(p, ·)` is right-continuous at every
`q ∈ [p, 1)`, including at `q = 0` when `p = 0`, outside the domain of `continuousOn_klBer`. -/
theorem tendsto_klBer_nhdsGT (hp : p ∈ Set.Icc 0 1) (hpq : p ≤ q) (hq : q < 1) :
    Tendsto (klBer p) (𝓝[>] q) (𝓝 (klBer p q)) := by
  rcases hpq.eq_or_lt with rfl | hpq
  · -- for `q = p`, `d(p, q') ≤ (q' - p) / (1 - q')` on `(p, 1)`, which tends to `0`
    rw [klBer_self]
    have hg : Tendsto (fun q' ↦ ENNReal.ofReal ((q' - p) / (1 - q'))) (𝓝[>] p) (𝓝 0) := by
      have hc : ContinuousAt (fun q' ↦ (q' - p) / (1 - q')) p :=
        ((continuous_id.sub continuous_const).continuousAt).div
          (continuous_const.sub continuous_id).continuousAt (by linarith)
      simpa [Function.comp_def] using
        ((ENNReal.continuous_ofReal.tendsto _).comp hc.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hq] with q' hq'I
    have hq'01 : q' ∈ Set.Ioo 0 1 := ⟨hp.1.trans_lt hq'I.1, hq'I.2⟩
    refine (klBer_le_ofReal_sq_sub_div hp hq'01).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (mul_pos hq'01.1 (sub_pos.2 hq'01.2)) (sub_pos.2 hq'01.2)]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith [hp.1] : q' - p ≤ q')
      (mul_nonneg (sub_nonneg.2 hq'I.1.le) (sub_pos.2 hq'01.2).le)]
  · -- for `p < q`, `q ∈ (0, 1)` and `d(p, ·)` is continuous at `q`
    have hcont : ContinuousAt (klBer p) q :=
      (continuousOn_klBer.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hq' ↦ ⟨hp, hq'⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨hp.1.trans_lt hpq, hq⟩)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The derivative of `q ↦ klBerReal p q` on `(0, 1)` is `(q - p) / (q (1 - q))`. -/
theorem hasDerivAt_klBerReal (p : ℝ) (hq : q ∈ Set.Ioo 0 1) :
    HasDerivAt (klBerReal p) ((q - p) / (q * (1 - q))) q := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have h : HasDerivAt (fun x ↦ -binEntropy p - (p * log x + (1 - p) * log (1 - x)))
      (-(p * q⁻¹ + (1 - p) * (-1 / (1 - q)))) q :=
    (((hasDerivAt_log hq0).const_mul p).add
      ((((hasDerivAt_id' q).const_sub 1).log hq1).const_mul (1 - p))).const_sub _
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx
    exact (klBerReal_eq_neg_binEntropy_sub hx.1.ne' hx.2.ne).trans (sub_sub _ _ _)

/-- On the right of `p`, `q ↦ klBerReal p q` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_klBerReal (p : ℝ) :
    StrictMonoOn (klBerReal p) (Set.Ici p ∩ Set.Ioo 0 1) := by
  have hint : interior (Set.Ici p ∩ Set.Ioo 0 1) = Set.Ioi p ∩ Set.Ioo 0 1 := by
    rw [interior_inter, interior_Ici, isOpen_Ioo.interior_eq]
  refine strictMonoOn_of_hasDerivWithinAt_pos ((convex_Ici p).inter (convex_Ioo 0 1))
    (f' := fun x ↦ (x - p) / (x * (1 - x)))
    (fun x hx ↦ (hasDerivAt_klBerReal p hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_klBerReal p (hint ▸ hx).2).hasDerivWithinAt) fun x hx ↦ ?_
  rw [hint] at hx
  exact div_pos (sub_pos.2 hx.1) (mul_pos hx.2.1 (sub_pos.2 hx.2.2))

/-- On the left of `p`, `q ↦ klBerReal p q` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_klBerReal (p : ℝ) :
    StrictAntiOn (klBerReal p) (Set.Iic p ∩ Set.Ioo 0 1) := by
  have hint : interior (Set.Iic p ∩ Set.Ioo 0 1) = Set.Iio p ∩ Set.Ioo 0 1 := by
    rw [interior_inter, interior_Iic, isOpen_Ioo.interior_eq]
  refine strictAntiOn_of_hasDerivWithinAt_neg ((convex_Iic p).inter (convex_Ioo 0 1))
    (f' := fun x ↦ (x - p) / (x * (1 - x)))
    (fun x hx ↦ (hasDerivAt_klBerReal p hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_klBerReal p (hint ▸ hx).2).hasDerivWithinAt) fun x hx ↦ ?_
  rw [hint] at hx
  exact div_neg_of_neg_of_pos (sub_neg.2 hx.1) (mul_pos hx.2.1 (sub_pos.2 hx.2.2))

/-- For `p ∈ [0, 1]`, `q ↦ klBer p q` is strictly increasing on `[p, 1]`. -/
theorem strictMonoOn_klBer (hp : p ∈ Set.Icc 0 1) : StrictMonoOn (klBer p) (Set.Icc p 1) := by
  intro q₁ hq₁ q₂ hq₂ h
  have hq₁' : q₁ ∈ Set.Icc 0 1 := ⟨hp.1.trans hq₁.1, hq₁.2⟩
  have hq₂' : q₂ ∈ Set.Icc 0 1 := ⟨hp.1.trans hq₂.1, hq₂.2⟩
  rcases hq₁.1.eq_or_lt with rfl | hpq₁
  · rw [klBer_self, pos_iff_ne_zero, ne_eq, klBer_eq_zero_iff hp hq₂']
    exact h.ne
  have hq₁01 : q₁ ∈ Set.Ioo 0 1 := ⟨hp.1.trans_lt hpq₁, h.trans_le hq₂.2⟩
  rcases hq₂.2.eq_or_lt with rfl | hq₂1
  · rw [(klBer_eq_top_iff hp hq₂').2 (Or.inr ⟨rfl, (hpq₁.trans hq₁01.2).ne⟩)]
    exact (klBer_ne_top hq₁01).lt_top
  have hq₂01 : q₂ ∈ Set.Ioo 0 1 := ⟨hq₁01.1.trans h, hq₂1⟩
  rw [klBer_eq_ofReal_klBerReal hp hq₁' (klBer_ne_top hq₁01),
    klBer_eq_ofReal_klBerReal hp hq₂' (klBer_ne_top hq₂01),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (klBerReal_nonneg_of_klBer_ne_top hp hq₁' (klBer_ne_top hq₁01))]
  exact strictMonoOn_klBerReal p ⟨hq₁.1, hq₁01⟩ ⟨hq₂.1, hq₂01⟩ h

/-- For `p ∈ [0, 1]`, `q ↦ klBer p q` is strictly decreasing on `[0, p]`. -/
theorem strictAntiOn_klBer (hp : p ∈ Set.Icc 0 1) : StrictAntiOn (klBer p) (Set.Icc 0 p) := by
  intro q₁ hq₁ q₂ hq₂ h
  rw [← klBer_one_sub_one_sub p q₁, ← klBer_one_sub_one_sub p q₂]
  exact strictMonoOn_klBer ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
    ⟨sub_le_sub_left hq₂.2 1, sub_le_self _ hq₂.1⟩ ⟨sub_le_sub_left hq₁.2 1, sub_le_self _ hq₁.1⟩
    (sub_lt_sub_left h 1)

/-- **Quasi-convexity** of the binary relative entropy in its second argument: on an interval
`[q₁, q₂]`, `klBer p` is at most the larger of its values at the endpoints. -/
theorem klBer_le_max {q₁ q₂ : ℝ} (h₁ : q₁ ≤ q) (h₂ : q ≤ q₂) :
    klBer p q ≤ max (klBer p q₁) (klBer p q₂) := by
  rw [← klBer_projIcc p q, ← klBer_projIcc p q₁, ← klBer_projIcc p q₂]
  set p' := Set.projIcc 0 1 zero_le_one p
  have h₁' := Set.monotone_projIcc zero_le_one h₁
  have h₂' := Set.monotone_projIcc zero_le_one h₂
  set r := Set.projIcc 0 1 zero_le_one q
  set r₁ := Set.projIcc 0 1 zero_le_one q₁
  set r₂ := Set.projIcc 0 1 zero_le_one q₂
  rcases le_total (r : ℝ) p' with hqp | hpq
  · exact le_max_of_le_left ((strictAntiOn_klBer p'.property).antitoneOn
      ⟨r₁.property.1, h₁'.trans hqp⟩ ⟨r.property.1, hqp⟩ h₁')
  · exact le_max_of_le_right ((strictMonoOn_klBer p'.property).monotoneOn ⟨hpq, r.property.2⟩
      ⟨hpq.trans h₂', r₂.property.2⟩ h₂')

/-- For every real `p`, `q ↦ klBer p q` is monotone on `[p, ∞)`. -/
theorem monotoneOn_klBer (p : ℝ) : MonotoneOn (klBer p) (Set.Ici p) := by
  intro q₁ hq₁ q₂ hq₂ h
  rw [← klBer_projIcc p q₁, ← klBer_projIcc p q₂]
  exact (strictMonoOn_klBer (Set.projIcc 0 1 zero_le_one p).property).monotoneOn
    ⟨Set.monotone_projIcc zero_le_one hq₁, (Set.projIcc 0 1 zero_le_one q₁).property.2⟩
    ⟨Set.monotone_projIcc zero_le_one hq₂, (Set.projIcc 0 1 zero_le_one q₂).property.2⟩
    (Set.monotone_projIcc zero_le_one h)

/-! ### Monotonicity in the first argument -/

/-- For `p, q ∉ {0, 1}`, the derivative of `p ↦ klBerReal p q` at `p` is the difference of
log-odds `(log p - log (1 - p)) - (log q - log (1 - q))`. -/
theorem hasDerivAt_klBerReal_left (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    HasDerivAt (fun p ↦ klBerReal p q) (log p - log (1 - p) - (log q - log (1 - q))) p := by
  have h : HasDerivAt (fun x ↦ -binEntropy x - (x * log q + (1 - x) * log (1 - q)))
      (-(log (1 - p) - log p) - (1 * log q + -1 * log (1 - q))) p :=
    (hasDerivAt_binEntropy hp0 hp1).neg.sub
      (((hasDerivAt_id' p).mul_const _).add (((hasDerivAt_id' p).const_sub 1).mul_const _))
  rw [funext fun x ↦ (klBerReal_eq_neg_binEntropy_sub (p := x) hq0 hq1).trans (sub_sub _ _ _)]
  exact h.congr_deriv (by ring)

/-- For `q ∈ (0, 1)`, `p ↦ klBerReal p q` is strictly decreasing on `[0, q]`. -/
theorem strictAntiOn_klBerReal_left (hq : q ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun p ↦ klBerReal p q) (Set.Icc 0 q) := by
  have hcont : Continuous fun p ↦ klBerReal p q :=
    continuousOn_klBerReal.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, hq⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 q) hcont.continuousOn
    (f' := fun p ↦ log p - log (1 - p) - (log q - log (1 - q))) (fun x hx ↦ ?_) fun x hx ↦ ?_
  all_goals rw [interior_Icc] at hx
  · exact (hasDerivAt_klBerReal_left hx.1.ne' (hx.2.trans hq.2).ne hq.1.ne'
      hq.2.ne).hasDerivWithinAt
  · have h₁ := log_lt_log hx.1 hx.2
    have h₂ := log_lt_log (sub_pos.2 hq.2) (sub_lt_sub_left hx.2 1)
    linarith

/-- For every real `q`, `p ↦ klBer p q` is antitone on `(-∞, q]`: moving the first argument
towards the second decreases the binary relative entropy. -/
theorem antitoneOn_klBer_left (q : ℝ) : AntitoneOn (fun p ↦ klBer p q) (Set.Iic q) := by
  -- The case of `p₁ ≤ p₂ ≤ q` in `[0, 1]`.
  have key {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (h₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ q) (hq : q ≤ 1) :
      klBer p₂ q ≤ klBer p₁ q := by
    have hp₁' : p₁ ∈ Set.Icc 0 1 := ⟨hp₁, h₁₂.trans (hp₂.trans hq)⟩
    have hp₂' : p₂ ∈ Set.Icc 0 1 := ⟨hp₁.trans h₁₂, hp₂.trans hq⟩
    rcases (hp₁.trans (h₁₂.trans hp₂)).eq_or_lt with rfl | hq0
    · rw [le_antisymm hp₂ (hp₁.trans h₁₂), le_antisymm (h₁₂.trans hp₂) hp₁]
    rcases hq.eq_or_lt with rfl | hq1
    · rcases hp₂.eq_or_lt with rfl | hp₂1
      · simp
      rw [(klBer_eq_top_iff hp₁' ⟨zero_le_one, le_rfl⟩).2
        (Or.inr ⟨rfl, (h₁₂.trans_lt hp₂1).ne⟩)]
      exact le_top
    have hq' : q ∈ Set.Ioo 0 1 := ⟨hq0, hq1⟩
    rw [klBer_eq_ofReal_klBerReal hp₁' (Set.Ioo_subset_Icc_self hq') (klBer_ne_top hq'),
      klBer_eq_ofReal_klBerReal hp₂' (Set.Ioo_subset_Icc_self hq') (klBer_ne_top hq')]
    exact ENNReal.ofReal_le_ofReal <| (strictAntiOn_klBerReal_left hq').antitoneOn
      ⟨hp₁, h₁₂.trans hp₂⟩ ⟨hp₁.trans h₁₂, hp₂⟩ h₁₂
  intro p₁ hp₁ p₂ hp₂ h
  simp only
  rw [← klBer_projIcc p₁ q, ← klBer_projIcc p₂ q]
  exact key (Set.projIcc 0 1 zero_le_one p₁).property.1 (Set.monotone_projIcc zero_le_one h)
    (Set.monotone_projIcc zero_le_one hp₂) (Set.projIcc 0 1 zero_le_one q).property.2

/-- The binary relative entropy increases as its arguments move apart: if `q ≤ q' ≤ p' ≤ p`, then
`d(p', q') ≤ d(p, q)`. -/
theorem klBer_le_klBer {p' q' : ℝ} (hq : q ≤ q') (hqp : q' ≤ p') (hp : p' ≤ p) :
    klBer p' q' ≤ klBer p q := by
  calc klBer p' q' = klBer (1 - p') (1 - q') := (klBer_one_sub_one_sub p' q').symm
    _ ≤ klBer (1 - p) (1 - q') := antitoneOn_klBer_left (1 - q')
        (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 (by linarith)) (by linarith)
    _ ≤ klBer (1 - p) (1 - q) := monotoneOn_klBer (1 - p)
        (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)
    _ = klBer p q := klBer_one_sub_one_sub p q

/-- **Three-point inequality** for the binary relative entropy [LS, Lemma 10.2]: if `p ≤ q ≤ r`,
then `d(p, q) + d(q, r) ≤ d(p, r)`. With `q = r - ε`, moving the second argument from `r` towards
`p` by `ε` decreases `d(p, ·)` by at least `d(r - ε, r)`. -/
theorem klBer_add_klBer_le {r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) :
    klBer p q + klBer q r ≤ klBer p r := by
  -- The case of `p ≤ q ≤ r` in `[0, 1]`.
  have key {p q r : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) :
      klBer p q + klBer q r ≤ klBer p r := by
    rcases hpq.eq_or_lt with hpq | hpq
    · simp [hpq]
    rcases hqr.eq_or_lt with hqr | hqr
    · simp [hqr]
    have hp' : p ∈ Set.Icc 0 1 := ⟨hp, by linarith⟩
    have hq' : q ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    rcases hr.eq_or_lt with rfl | hr1
    · rw [(klBer_eq_top_iff hp' ⟨zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, by linarith⟩)]
      exact le_top
    have hr' : r ∈ Set.Ioo 0 1 := ⟨by linarith, hr1⟩
    rw [klBer_eq_ofReal_klBerReal hp' (Set.Ioo_subset_Icc_self hq') (klBer_ne_top hq'),
      klBer_eq_ofReal_klBerReal (Set.Ioo_subset_Icc_self hq') (Set.Ioo_subset_Icc_self hr')
        (klBer_ne_top hr'),
      klBer_eq_ofReal_klBerReal hp' (Set.Ioo_subset_Icc_self hr') (klBer_ne_top hr'),
      ← ENNReal.ofReal_add
        (klBerReal_nonneg_of_klBer_ne_top hp' (Set.Ioo_subset_Icc_self hq') (klBer_ne_top hq'))
        (klBerReal_nonneg_of_klBer_ne_top (Set.Ioo_subset_Icc_self hq')
          (Set.Ioo_subset_Icc_self hr') (klBer_ne_top hr'))]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `d(p, r) - d(p, q)` is affine in `p`, with value `d(q, r)` at `p = q` and a nonpositive
    -- slope `(log q - log r) - (log (1 - q) - log (1 - r))`
    have h₁ : p * log (p / r) = p * log (p / q) + p * (log q - log r) := by
      rcases hp.eq_or_lt with rfl | hp0
      · simp
      rw [log_div hp0.ne' (by linarith), log_div hp0.ne' hq'.1.ne']
      ring
    have h₂ : (1 - p) * log ((1 - p) / (1 - r)) =
        (1 - p) * log ((1 - p) / (1 - q)) + (1 - p) * (log (1 - q) - log (1 - r)) := by
      rw [log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
      ring
    have h₃ := klBerReal_eq_of_ne (p := q) hr'.1.ne' hr'.2.ne
    have hA : log q - log r ≤ 0 := by linarith [log_le_log hq'.1 hqr.le]
    have hB : 0 ≤ log (1 - q) - log (1 - r) := by
      linarith [log_le_log (sub_pos.2 hr1) (by linarith : 1 - r ≤ 1 - q)]
    rw [klBerReal_apply p r, h₁, h₂, h₃, klBerReal_apply p q]
    nlinarith [mul_nonneg (sub_nonneg.2 hpq.le) (sub_nonneg.2 (hA.trans hB))]
  rw [← klBer_projIcc p q, ← klBer_projIcc q r, ← klBer_projIcc p r]
  exact key (Set.projIcc 0 1 zero_le_one p).property.1 (Set.monotone_projIcc zero_le_one hpq)
    (Set.monotone_projIcc zero_le_one hqr) (Set.projIcc 0 1 zero_le_one r).property.2

/-! ### Convexity -/

/-- **Joint convexity of the binary relative entropy**: for `p, q, p', q' ∈ [0, 1]` and weights
`a, b ≥ 0` with `a + b = 1`, `d(a p + b p', a q + b q') ≤ a d(p, q) + b d(p', q')`, the values
`∞` included. The Bernoulli law of a mixture of two parameters is the mixture of the two
Bernoulli laws (`ProbabilityTheory.bernoulliMeasure_eq_smul_add_smul`), and the relative entropy
is jointly convex (`ProbabilityTheory.klDiv_smul_add_smul_le`). In particular `d` is convex in
each argument [LS, Lemma 10.2]. -/
theorem klBer_mul_add_mul_le {p' q' : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hp' : p' ∈ Set.Icc 0 1) (hq' : q' ∈ Set.Icc 0 1) {a b : ℝ≥0} (hab : a + b = 1) :
    klBer (a * p + b * p') (a * q + b * q') ≤ a * klBer p q + b * klBer p' q' := by
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have hb : (b : ℝ) = 1 - a := by linarith
  have hmem {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      (a : ℝ) * u + b * v ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using convex_Icc (0 : ℝ) 1 hu hv a.property b.property hab'
  rw [klBer_of_mem_Icc hp hq, klBer_of_mem_Icc hp' hq',
    klBer_of_mem_Icc (hmem hp hp') (hmem hq hq'),
    bernoulliMeasure_eq_smul_add_smul (c := ⟨_, hmem hp hp'⟩) (a := ⟨p, hp⟩) (b := ⟨p', hp'⟩)
      (t := a) _ _ (hab ▸ le_self_add) (by simp [hb]),
    bernoulliMeasure_eq_smul_add_smul (c := ⟨_, hmem hq hq'⟩) (a := ⟨q, hq⟩) (b := ⟨q', hq'⟩)
      (t := a) _ _ (hab ▸ le_self_add) (by simp [hb]), tsub_eq_of_eq_add_rev hab.symm]
  exact klDiv_smul_add_smul_le _ _ _ _ a b

/-- The binary relative entropy is jointly convex on `[0, 1] × [0, 1]`, as a function with values
in `ℝ≥0∞` and weights in `ℝ≥0`: `LMLExplore.klBer_mul_add_mul_le` as a `ConvexOn` statement. -/
theorem convexOn_klBer :
    ConvexOn ℝ≥0 (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) (Function.uncurry klBer) := by
  refine ⟨fun z hz w hw a b _ _ hab ↦ ?_, fun z hz w hw a b _ _ hab ↦ ?_⟩
  · have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
    simpa [NNReal.smul_def] using
      (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) hz hw a.property b.property hab'
  · simpa [Function.uncurry, NNReal.smul_def, ENNReal.smul_def] using
      klBer_mul_add_mul_le hz.1 hz.2 hw.1 hw.2 hab

/-- The real-valued binary relative entropy is jointly convex on `[0, 1] × (0, 1)`, where it is
the finite value of `d`. -/
theorem convexOn_klBerReal :
    ConvexOn ℝ (Set.Icc 0 1 ×ˢ Set.Ioo 0 1) (Function.uncurry klBerReal) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Ioo 0 1), fun z hz w hw a b ha hb hab ↦ ?_⟩
  have hzw := (convex_Icc (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1) hz hw ha hb hab
  have h₁ : a * z.1 + b * w.1 ∈ Set.Icc 0 1 := by simpa using hzw.1
  have h₂ : a * z.2 + b * w.2 ∈ Set.Ioo 0 1 := by simpa using hzw.2
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hz' : (a : ℝ≥0∞) * klBer z.1 z.2 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (klBer_ne_top hz.2)
  have hw' : (b : ℝ≥0∞) * klBer w.1 w.2 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (klBer_ne_top hw.2)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hz', hw'⟩)
    (klBer_mul_add_mul_le hz.1 (Set.Ioo_subset_Icc_self hz.2) hw.1
      (Set.Ioo_subset_Icc_self hw.2) (by exact_mod_cast hab))
  rw [ENNReal.toReal_add hz' hw', ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_klBer hz.1 (Set.Ioo_subset_Icc_self hz.2) (klBer_ne_top hz.2),
    toReal_klBer hw.1 (Set.Ioo_subset_Icc_self hw.2) (klBer_ne_top hw.2),
    toReal_klBer h₁ (Set.Ioo_subset_Icc_self h₂) (klBer_ne_top h₂)] at h
  simpa [Function.uncurry] using h

/-- For `q ∈ (0, 1)`, `p ↦ d(p, q)` is strictly convex on `[0, 1]` [LS, Lemma 10.2]: it is the
negative binary entropy plus an affine function of `p`. -/
theorem strictConvexOn_klBerReal_left (hq : q ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ (Set.Icc 0 1) (fun p ↦ klBerReal p q) := by
  have haff : ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ ↦ p * log q + (1 - p) * log (1 - q)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (log (1 - q)) * hab
  rw [funext fun p ↦
    (klBerReal_eq_neg_binEntropy_sub (p := p) hq.1.ne' hq.2.ne).trans (sub_sub _ _ _)]
  exact strictConcave_binEntropy.neg.sub_concaveOn haff

/-- For `p ∈ [0, 1]`, `q ↦ d(p, q)` is strictly convex on `(0, 1)` [LS, Lemma 10.2]: its
derivative `(q - p) / (q (1 - q)) = (1 - p) / (1 - q) - p / q` is strictly increasing. -/
theorem strictConvexOn_klBerReal (hp : p ∈ Set.Icc 0 1) :
    StrictConvexOn ℝ (Set.Ioo 0 1) (klBerReal p) := by
  have hc : ContinuousOn (fun q ↦ Function.uncurry klBerReal (p, q)) (Set.Ioo 0 1) :=
    continuousOn_klBerReal.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨trivial, hq⟩
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) hc ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  have e {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
      (z - p) / (z * (1 - z)) = (1 - p) / (1 - z) - p / z := by
    have : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    field_simp [hz.1.ne']
    ring
  rw [(hasDerivAt_klBerReal p hx).deriv, (hasDerivAt_klBerReal p hy).deriv, e hx, e hy]
  rcases hp.2.lt_or_eq with hp1 | rfl
  · have : (1 - p) / (1 - x) < (1 - p) / (1 - y) :=
      div_lt_div_of_pos_left (sub_pos.2 hp1) (sub_pos.2 hy.2) (by linarith)
    have : p / y ≤ p / x := div_le_div_of_nonneg_left hp.1 hx.1 hxy.le
    linarith
  · simpa using one_div_lt_one_div_of_lt hx.1 hxy

/-! ### Semicontinuity and measurability -/

/-- The binary relative entropy is jointly lower semicontinuous. -/
theorem lowerSemicontinuous_klBer : LowerSemicontinuous (Function.uncurry klBer) := by
  let B : ℝ → ProbabilityMeasure ℝ := fun p ↦
    ⟨Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one p), inferInstance⟩
  have hB : Continuous B := by
    refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun f ↦ ?_
    simp only [B, ProbabilityMeasure.coe_mk, integral_bernoulliMeasure, smul_eq_mul]
    have : Continuous fun p : ℝ ↦ (Set.projIcc 0 1 zero_le_one p : ℝ) :=
      continuous_subtypeVal.comp continuous_projIcc
    fun_prop
  convert TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
    ((hB.comp continuous_fst).prodMk (hB.comp continuous_snd)) using 1
  ext ⟨p, q⟩
  -- The right-hand side is `klDiv (B p) (B q)` with the coercions of `B p` and `B q` unfolded,
  -- which `simp` does not reduce under the coercion to measures.
  exact klBer_def p q

/-- The binary relative entropy is jointly measurable. -/
theorem measurable_klBer : Measurable (Function.uncurry klBer) :=
  lowerSemicontinuous_klBer.measurable

@[fun_prop]
theorem _root_.Measurable.klBer {α : Type*} {mα : MeasurableSpace α} {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ klBer (f x) (g x) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    measurable_klBer.comp (hf.prodMk hg)

/-! ### The binary relative entropy between `p` and `1 - p` -/

/-- `d(p, 1 - p) = (1 - 2p) log ((1 - p) / p)`. -/
theorem klBerReal_one_sub_right (p : ℝ) :
    klBerReal p (1 - p) = (1 - 2 * p) * log ((1 - p) / p) := by
  rw [klBerReal_apply, sub_sub_cancel, ← inv_div (1 - p) p, Real.log_inv]
  ring

/-- For `p ∈ (0, 1)`, `d(p, 1 - p) = (1 - 2p) log ((1 - p) / p)`. -/
theorem klBer_one_sub_right (hp : p ∈ Set.Ioo 0 1) :
    klBer p (1 - p) = ENNReal.ofReal ((1 - 2 * p) * log ((1 - p) / p)) := by
  have hq : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [klBer_eq_ofReal_klBerReal (Set.Ioo_subset_Icc_self hp) (Set.Ioo_subset_Icc_self hq)
    (klBer_ne_top hq), klBerReal_one_sub_right]

/-- Outside `(0, 1)`, `d(p, 1 - p) = ∞`. -/
theorem klBer_one_sub_right_eq_top (hp : p ∉ Set.Ioo 0 1) : klBer p (1 - p) = ∞ := by
  have key (r : ℝ) (hr : r ≤ 0) : klBer r (1 - r) = ∞ := by
    rw [← klBer_projIcc, Set.projIcc_of_le_left zero_le_one hr,
      Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 1 - r)]
    exact (klBer_eq_top_iff (by simp) (by simp)).2 (by simp)
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp
  rcases hp with h0 | h1
  · exact key p h0
  · simpa only [klBer_one_sub_one_sub] using key (1 - p) (by linarith)

/-- The binary relative entropy from `1 / 2` at a frequency `k / n`, scaled by `n`:
`n d(k / n, 1 / 2) = k log (2 k / n) + (n - k) log (2 (n - k) / n)`. It is the log-ratio
`log (k ^ k (n - k) ^ (n - k) / n ^ n) + n log 2` of the maximum likelihood of a word with `k`
heads among `n` tosses to its probability under a fair coin. -/
theorem mul_klBerReal_div_one_div_two (n k : ℝ) :
    n * klBerReal (k / n) (1 / 2) = k * log (2 * k / n) + (n - k) * log (2 * (n - k) / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h₁ : k / n / (1 / 2) = 2 * k / n := by field_simp
  have h₂ : (1 - k / n) / (1 - 1 / 2) = 2 * (n - k) / n := by field_simp; ring
  rw [klBerReal_apply, h₁, h₂]
  field_simp

/-- The tangent lines of the convex function `p ↦ 2p log p + (1 - 2p) log (1 - p)` on `(0, 1)`
lie below it. -/
private lemma tangent_le_two_mul_log_add (hp : p ∈ Set.Ioo 0 1) {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Ioo 0 1) :
    2 * p * log p₀ + (1 - 2 * p) * log (1 - p₀) + 1 - (1 - p) / (1 - p₀) ≤
      2 * p * log p + (1 - 2 * p) * log (1 - p) := by
  obtain ⟨h0, h1⟩ := hp
  obtain ⟨h0', h1'⟩ := hp₀
  have hq : 0 < 1 - p := by linarith
  have hq' : 0 < 1 - p₀ := by linarith
  -- Write `1 - 2p = 2 (1 - p) - 1` and use the tangent lines of `x ↦ x log x` at `p₀` and `1 - p₀`
  -- and of `x ↦ -log x` at `1 - p₀`, all three consequences of `log x ≤ x - 1`.
  have ha : p * (log p₀ - log p) ≤ p₀ - p := by
    calc p * (log p₀ - log p) = p * log (p₀ / p) := by rw [Real.log_div h0'.ne' h0.ne']
      _ ≤ p * (p₀ / p - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
      _ = p₀ - p := by field_simp
  have hb : (1 - p) * (log (1 - p₀) - log (1 - p)) ≤ (1 - p₀) - (1 - p) := by
    calc (1 - p) * (log (1 - p₀) - log (1 - p)) = (1 - p) * log ((1 - p₀) / (1 - p)) := by
          rw [Real.log_div hq'.ne' hq.ne']
      _ ≤ (1 - p) * ((1 - p₀) / (1 - p) - 1) := by
          gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
      _ = (1 - p₀) - (1 - p) := by field_simp
  have hc : log (1 - p) - log (1 - p₀) ≤ (1 - p) / (1 - p₀) - 1 := by
    rw [← Real.log_div hq.ne' hq'.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  linarith

/-- **Lower bound on `d(p, 1 - p)`**: for `p ∈ (0, 1)` and `c ≥ 2.4`,
`log (1 / (c p)) ≤ d(p, 1 - p)`. This is the bound `kl(δ, 1 - δ) ≥ log (1 / (2.4 δ))` of
Kaufmann, Cappé and Garivier. The constant `2.4` is nearly optimal: the inequality fails for
`c = 2.38` and `p = 0.32`. -/
theorem log_one_div_le_klBerReal {c : ℝ} (hc : 2.4 ≤ c) (hp : p ∈ Set.Ioo 0 1) :
    log (1 / (c * p)) ≤ klBerReal p (1 - p) := by
  obtain ⟨h0, h1⟩ := hp
  have hq : 0 < 1 - p := by linarith
  have h_le : log (1 / (c * p)) ≤ log (1 / (2.4 * p)) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) (by gcongr))
  refine h_le.trans ?_
  -- Numerical facts: `log 2.4 = 2 log 2 + log 3 - log 5`, and Mathlib's bounds on `log 2`,
  -- `log 3` and `log 5`.
  have h24 : log 2.4 = 2 * log 2 + log 3 - log 5 := by
    rw [(by norm_num : (2.4 : ℝ) = 2 ^ 2 * 3 / 5), Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hl3 := Real.log_three_gt_d9
  have hu5 := Real.log_five_lt_d9
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  rw [klBerReal_one_sub_right, one_div, Real.log_inv, Real.log_mul (by norm_num) h0.ne',
    Real.log_div hq.ne' h0.ne']
  -- Use the tangent line at `1 / 4` for `p ≤ 11 / 40` and the one at `1 / 3` for `p ≥ 11 / 40`.
  rcases le_total p (11 / 40) with hs | hs
  · have h := tangent_le_two_mul_log_add ⟨h0, h1⟩ (p₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
    have e1 : log (1 / 4) = -(2 * log 2) := by rw [one_div, Real.log_inv, Real.log_four_eq]
    have e2 : log (1 - 1 / 4) = log 3 - 2 * log 2 := by
      rw [(by norm_num : (1 : ℝ) - 1 / 4 = 3 / 2 ^ 2), Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    rw [e1, e2, (by ring : (1 - p) / (1 - 1 / 4) = 4 / 3 * (1 - p))] at h
    linarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 2 * log 3 - 4 / 3)]
  · have h := tangent_le_two_mul_log_add ⟨h0, h1⟩ (p₀ := 1 / 3) ⟨by norm_num, by norm_num⟩
    have e1 : log (1 / 3) = -log 3 := by rw [one_div, Real.log_inv]
    have e2 : log (1 - 1 / 3) = log 2 - log 3 := by
      rw [(by norm_num : (1 : ℝ) - 1 / 3 = 2 / 3), Real.log_div (by norm_num) (by norm_num)]
    rw [e1, e2, (by ring : (1 - p) / (1 - 1 / 3) = 3 / 2 * (1 - p))] at h
    linarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 3 / 2 - 2 * log 2)]

/-- **Lower bound on `d(p, 1 - p)`**: for every real `p` and `c ≥ 2.4`,
`log (1 / (c p)) ≤ d(p, 1 - p)`. Outside `(0, 1)`, `d(p, 1 - p) = ∞`. -/
theorem ofReal_log_one_div_le_klBer {c : ℝ} (hc : 2.4 ≤ c) (p : ℝ) :
    ENNReal.ofReal (log (1 / (c * p))) ≤ klBer p (1 - p) := by
  by_cases hp : p ∈ Set.Ioo 0 1
  swap
  · exact le_top.trans_eq (klBer_one_sub_right_eq_top hp).symm
  obtain ⟨h0, h1⟩ := hp
  have hq : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  rw [klBer_eq_ofReal_klBerReal ⟨h0.le, h1.le⟩ (Set.Ioo_subset_Icc_self hq) (klBer_ne_top hq)]
  exact ENNReal.ofReal_le_ofReal (log_one_div_le_klBerReal hc ⟨h0, h1⟩)

/-- **`d(p, 1 - p)` is unbounded as `p → 0⁺`**, since `d(p, 1 - p) ≥ log (1 / (3 p))`. -/
theorem tendsto_klBer_one_sub_right_nhdsGT_zero :
    Tendsto (fun p ↦ klBer p (1 - p)) (𝓝[>] 0) (𝓝 ∞) := by
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp (tendsto_log_atTop.comp ?_))
    (.of_forall fun p ↦ ofReal_log_one_div_le_klBer (c := 3) (by norm_num) p)
  simp_rw [one_div, mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)

/-- **`d(p, 1 - p)` grows like `log (1 / p)` as `p → 0⁺`**: for every `c < 1`,
`c log (1 / p) < d(p, 1 - p)` for all small enough `p > 0`. -/
theorem eventually_mul_log_one_div_lt_klBerReal {c : ℝ} (hc : c < 1) :
    ∀ᶠ p in 𝓝[>] 0, c * log (1 / p) < klBerReal p (1 - p) := by
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop (log 2.4 / (1 - c))] with p hp hlog
  -- `d(p, 1 - p) ≥ log (1 / p) - log 2.4`
  have h := log_one_div_le_klBerReal le_rfl hp
  rw [mul_comm, ← div_div, Real.log_div (one_div_pos.2 hp.1).ne' (by norm_num)] at h
  rw [div_lt_iff₀ (sub_pos.2 hc)] at hlog
  linarith

/-- **From `d(δ, 1 - δ)` to `log (1 / (c δ))`**: for `c ≥ 2.4`, a lower bound `X d(δ, 1 - δ) ≤ E`
valid for `δ ≤ 1 / 2` gives `X log (1 / (c δ)) ≤ E` for every real `δ`, since for `δ > 1 / 2` the
logarithm is negative. -/
theorem mul_ofReal_log_le_of_mul_klBer_le {c δ : ℝ} {X E : ℝ≥0∞} (hc : 2.4 ≤ c)
    (h : δ ≤ 1 / 2 → X * klBer δ (1 - δ) ≤ E) : X * ENNReal.ofReal (log (1 / (c * δ))) ≤ E := by
  rcases le_or_gt δ (1 / 2) with hδ | hδ
  · exact (mul_le_mul_right (ofReal_log_one_div_le_klBer hc δ) _).trans (h hδ)
  have h_neg : log (1 / (c * δ)) ≤ 0 :=
    log_nonpos (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))
  rw [ENNReal.ofReal_of_nonpos h_neg, mul_zero]
  exact zero_le

/-- **Lower bound on the binary relative entropy by the cross-entropy**: for `p ∈ [0, 1]` and
`q ∈ (0, 1)`, `p log (1 / q) ≤ d(p, q) + log 2`. The binary relative entropy is the binary
cross-entropy minus the binary entropy of `p`, which is at most `log 2`. -/
theorem mul_neg_log_le_klBerReal_add_log_two (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    p * -log q ≤ klBerReal p q + log 2 := by
  rw [klBerReal_eq_neg_binEntropy_sub hq.1.ne' hq.2.ne]
  have h : 0 ≤ (1 - p) * -log (1 - q) := mul_nonneg (by linarith [hp.2])
    (neg_nonneg.2 (log_nonpos (by linarith [hq.2]) (by linarith [hq.1])))
  linarith [binEntropy_le_log_two (p := p)]

/-- **From a relative entropy to a logarithmic lower bound.** Let `0 ≤ r`, `p < 1`, `0 < C` and
`c r < 1 - p`. There is a margin `η ∈ (0, 1 / 2]` such that, for every large `n`,
`δ_n = C n ^ (p - 1)` is at most `η`, and `d(1 - η, δ_n) ≤ X r` implies `c log n ≤ X`. In lower
bounds by change of measure, `X` is an expected number of samples, `r` the information of one
sample, and `δ_n` and `1 - η` bound the probabilities of an event under the two laws. -/
theorem exists_eventually_mul_log_le_of_klBerReal_le {c r p C : ℝ} (hr : 0 ≤ r) (hp : p < 1)
    (hC : 0 < C) (hcr : c * r < 1 - p) :
    ∃ η ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (p - 1) ≤ η ∧
      ∀ X : ℝ, klBerReal (1 - η) (C * (n : ℝ) ^ (p - 1)) ≤ X * r → c * log n ≤ X := by
  -- a margin `η` with `c r + ε ≤ (1 - η) (1 - p)`
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, c * r + 2 * ε = 1 - p :=
    ⟨(1 - p - c * r) / 2, by linarith, by ring⟩
  obtain ⟨η, hη0, hη⟩ := exists_between (lt_min one_half_pos (div_pos hε (sub_pos.2 hp)))
  obtain ⟨hη2, hηp⟩ := lt_min_iff.1 hη
  rw [lt_div_iff₀ (sub_pos.2 hp)] at hηp
  refine ⟨η, ⟨hη0, hη2.le⟩, ?_⟩
  -- the values of `n` at which the bound is proved
  have h1 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (p - 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 hp)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  have h2 : ∀ᶠ n : ℕ in atTop, (1 - η) * log C + log 2 < ε * log n :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε).eventually_gt_atTop _
  filter_upwards [h1.eventually_le_const hη0, h2, eventually_gt_atTop 0] with n h1n h2n hn
  refine ⟨h1n, fun X hkl ↦ ?_⟩
  by_contra! hlt
  -- `(1 - η) ((1 - p) log n - log C) ≤ d(1 - η, δ_n) + log 2`
  have hent := mul_neg_log_le_klBerReal_add_log_two (p := 1 - η)
    (q := C * (n : ℝ) ^ (p - 1)) ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at hent
  -- `X r ≤ c r log n` and `η (1 - p) log n ≤ ε log n`
  have hXr := mul_le_mul_of_nonneg_right hlt.le hr
  have hηL := mul_le_mul_of_nonneg_right hηp.le (log_natCast_nonneg n)
  have hεn : (c * r + 2 * ε) * log n = (1 - p) * log n := by rw [hεr]
  linarith

/-- **Lower bound on the binary relative entropy by the cross-entropy**: for `p, q ∈ [0, 1]`,
`p log (1 / q) ≤ d(p, q) + log 2`, in `ℝ≥0∞`, where `log (1 / q) = -log q` is `∞` at `q = 0`. -/
theorem ofReal_mul_neg_log_le_klBer_add_log_two (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ENNReal.ofReal p * (-ENNReal.log (ENNReal.ofReal q)).toENNReal ≤
      klBer p q + ENNReal.ofReal (log 2) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · -- For `q = 0`, both sides are `∞` unless `p = 0`.
    rcases hp.1.eq_or_lt with rfl | hp0
    · simp
    have : klBer p 0 = ∞ := (klBer_eq_top_iff hp ⟨le_rfl, zero_le_one⟩).2 (by simp [hp0.ne'])
    simp [this]
  rcases hq.2.eq_or_lt with rfl | hq1
  · simp
  rw [ENNReal.log_ofReal_of_pos hq0, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_mul hp.1, klBer_eq_ofReal_klBerReal hp hq (klBer_ne_top ⟨hq0, hq1⟩)]
  exact (ENNReal.ofReal_le_ofReal (mul_neg_log_le_klBerReal_add_log_two hp ⟨hq0, hq1⟩)).trans
    ENNReal.ofReal_add_le

/-- For `p ∈ (0, 1]`, the binary relative entropy `d(p, q)` tends to infinity as `q → 0⁺`, since
`p log (1 / q) ≤ d(p, q) + log 2`. -/
theorem tendsto_klBerReal_nhdsGT_zero (hp : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (klBerReal p) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-log 2)
    ((tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).const_mul_atTop hp))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with q hq
  have h := mul_neg_log_le_klBerReal_add_log_two ⟨hp.le, hp1⟩ hq
  simp only [Function.comp_apply]
  linarith

/-- For `p ∈ [0, 1)`, the binary relative entropy `d(p, q)` tends to infinity as `q → 1⁻`, by the
symmetry `d(1 - p, 1 - q) = d(p, q)`. -/
theorem tendsto_klBerReal_nhdsLT_one (hp0 : 0 ≤ p) (hp : p < 1) :
    Tendsto (klBerReal p) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q (hq : q < 1) ↦ sub_pos.2 hq⟩
  refine ((tendsto_klBerReal_nhdsGT_zero (sub_pos.2 hp) (by linarith)).comp h).congr fun q ↦ ?_
  exact klBerReal_one_sub p q

/-- **Lower bound on the binary relative entropy by `klFun`**: for `p ≤ 1`, `q ≠ 0` and `q < 1`,
`q klFun (p / q) ≤ d(p, q)`, with `klFun x = x log x + 1 - x`. For `p, q ∈ (0, 1)` with `p / q`
bounded away from `1`, the bound is of the order of `q`, where Pinsker's inequality only gives the
order `q²`. -/
theorem mul_klFun_div_le_klBerReal (hp : p ≤ 1) (hq0 : q ≠ 0) (hq1 : q < 1) :
    q * klFun (p / q) ≤ klBerReal p q := by
  -- The first term of `d(p, q)` is `q (p / q) log (p / q)`, and the second,
  -- `(1 - p) log ((1 - p) / (1 - q))`, is at least `q - p` since `log x ≥ 1 - 1 / x`.
  have h4 : q - p ≤ (1 - p) * log ((1 - p) / (1 - q)) := by
    rcases hp.eq_or_lt with rfl | hp
    · simp only [sub_self, zero_mul]
      linarith
    have h1 : 0 < 1 - p := sub_pos.2 hp
    have h2 : 0 < 1 - q := sub_pos.2 hq1
    have h3 : (1 - p) * (1 - ((1 - p) / (1 - q))⁻¹) = q - p := by
      field_simp
      ring
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos h1 h2)) h1.le
  rw [klBerReal_apply, mul_klFun_div hq0]
  linarith

/-! ### The upper confidence level -/

/-- The **upper confidence level** `U(p, c) = max {q ∈ [p, 1] | d(p, q) ≤ c}` of the KL-UCB
algorithm: the largest mean `q ≥ p` of a Bernoulli law within relative entropy `c` of the
Bernoulli law of mean `p`. For `p ≤ 1` the maximum is attained (`LMLExplore.klUpper_mem_Icc`,
`LMLExplore.klBer_klUpper_le`); for `p > 1` the set is empty and `klUpper p c = 0`. -/
noncomputable def klUpper (p : ℝ) (c : ℝ≥0∞) : ℝ :=
  sSup {q | q ∈ Set.Icc p 1 ∧ klBer p q ≤ c}

theorem klUpper_def (p : ℝ) (c : ℝ≥0∞) :
    klUpper p c = sSup {q | q ∈ Set.Icc p 1 ∧ klBer p q ≤ c} := by
  rw [klUpper]

variable {r : ℝ} {c c' : ℝ≥0∞}

/-- For `p ≤ 1`, `klUpper p c` belongs to the set it is the supremum of. -/
private lemma klUpper_mem (hp : p ≤ 1) (c : ℝ≥0∞) :
    klUpper p c ∈ {q | q ∈ Set.Icc p 1 ∧ klBer p q ≤ c} := by
  have hclosed : IsClosed {q | q ∈ Set.Icc p 1 ∧ klBer p q ≤ c} := isClosed_Icc.inter
    ((lowerSemicontinuous_klBer.comp (continuous_const.prodMk continuous_id)).isClosed_preimage c)
  rw [klUpper_def]
  exact hclosed.csSup_mem ⟨p, ⟨le_rfl, hp⟩, by simp⟩ ⟨1, fun q hq ↦ hq.1.2⟩

/-- For `p ≤ 1`, the upper confidence level lies in `[p, 1]`. -/
theorem klUpper_mem_Icc (hp : p ≤ 1) (c : ℝ≥0∞) : klUpper p c ∈ Set.Icc p 1 :=
  (klUpper_mem hp c).1

/-- For `p ≤ 1`, the upper confidence level is at relative entropy at most `c` from `p`:
`d(p, U(p, c)) ≤ c`. -/
theorem klBer_klUpper_le (hp : p ≤ 1) (c : ℝ≥0∞) : klBer p (klUpper p c) ≤ c :=
  (klUpper_mem hp c).2

/-- **Characterization of the upper confidence level**: a point `q ∈ [p, 1]` is at most
`klUpper p c` if and only if `d(p, q) ≤ c`. -/
theorem le_klUpper_iff (hq : q ∈ Set.Icc p 1) : q ≤ klUpper p c ↔ klBer p q ≤ c := by
  have hp := hq.1.trans hq.2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (monotoneOn_klBer p hq.1 (klUpper_mem_Icc hp c).1 h).trans (klBer_klUpper_le hp c)
  · rw [klUpper_def]
    exact le_csSup ⟨1, fun r hr ↦ hr.1.2⟩ ⟨hq, h⟩

/-- For `p > 1`, the set defining `klUpper p c` is empty and `klUpper p c = 0`. -/
theorem klUpper_of_one_lt (hp : 1 < p) (c : ℝ≥0∞) : klUpper p c = 0 := by
  have h : {q | q ∈ Set.Icc p 1 ∧ klBer p q ≤ c} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq ↦ (hp.trans_le (hq.1.1.trans hq.1.2)).false
  rw [klUpper_def, h, Real.sSup_empty]

/-- The upper confidence level is monotone in both arguments. -/
theorem klUpper_mono {p p' : ℝ} (hp : p ≤ p') (hp' : p' ≤ 1) (hc : c ≤ c') :
    klUpper p c ≤ klUpper p' c' := by
  rcases le_total (klUpper p c) p' with h | h
  · exact h.trans (klUpper_mem_Icc hp' c').1
  rw [le_klUpper_iff ⟨h, (klUpper_mem_Icc (hp.trans hp') c).2⟩]
  exact (antitoneOn_klBer_left _ (klUpper_mem_Icc (hp.trans hp') c).1 h hp).trans
    ((klBer_klUpper_le (hp.trans hp') c).trans hc)

/-- The upper confidence level is monotone in the level `c`, for every real `p`. -/
theorem monotone_klUpper (p : ℝ) : Monotone (klUpper p) := by
  intro c c' hc
  rcases le_or_gt p 1 with hp | hp
  · exact klUpper_mono le_rfl hp hc
  · rw [klUpper_of_one_lt hp, klUpper_of_one_lt hp]

/-- `U(p, 0) = p`. -/
@[simp]
theorem klUpper_zero (hp : p ∈ Set.Icc 0 1) : klUpper p 0 = p := by
  have hU := klUpper_mem_Icc hp.2 0
  have h := klBer_klUpper_le hp.2 0
  rw [nonpos_iff_eq_zero, klBer_eq_zero_iff hp ⟨hp.1.trans hU.1, hU.2⟩] at h
  exact h.symm

/-- `U(1, c) = 1`. -/
@[simp]
theorem klUpper_one_left (c : ℝ≥0∞) : klUpper 1 c = 1 :=
  le_antisymm (klUpper_mem_Icc le_rfl c).2 (klUpper_mem_Icc le_rfl c).1

/-- **Upper confidence level at the empirical mean `0`**: `U(0, c) = 1 - exp (-c)` for finite
`c`, since `d(0, q) = -log (1 - q)` for `q < 1`. -/
@[simp]
theorem klUpper_zero_left (c : ℝ≥0) : klUpper 0 c = 1 - exp (-(c : ℝ)) := by
  have hu : 1 - exp (-(c : ℝ)) ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 c.property)), sub_le_self _ (exp_pos _).le⟩
  have hklu : klBer 0 (1 - exp (-(c : ℝ))) = c := by
    rw [klBer_zero_left (sub_lt_self _ (exp_pos _)), sub_sub_cancel, log_exp, neg_neg,
      ENNReal.ofReal_coe_nnreal]
  refine le_antisymm ?_ ((le_klUpper_iff hu).2 hklu.le)
  rw [← (strictMonoOn_klBer ⟨le_rfl, zero_le_one⟩).le_iff_le (klUpper_mem_Icc zero_le_one _) hu,
    hklu]
  exact klBer_klUpper_le zero_le_one _

/-- `U(p, ∞) = 1` for `p ≤ 1`. -/
@[simp]
theorem klUpper_top (hp : p ≤ 1) : klUpper p ∞ = 1 :=
  le_antisymm (klUpper_mem_Icc hp ∞).2 ((le_klUpper_iff ⟨hp, le_rfl⟩).2 le_top)

/-- `U(p, c) → 1` as `c → ∞`. -/
theorem tendsto_klUpper_nhds_top (hp : p ≤ 1) : Tendsto (klUpper p) (𝓝 ∞) (𝓝 1) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact tendsto_const_nhds.congr fun c ↦ (klUpper_one_left c).symm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
    Eventually.of_forall fun c ↦ (klUpper_mem_Icc hp.le c).2.trans_lt ha⟩
  -- A point `q ∈ [p, 1)` above `a`, at finite relative entropy from `p`.
  set q := max p ((max a 0 + 1) / 2)
  have hq0 : 0 < q := lt_max_of_lt_right (by positivity)
  have hq1 : q < 1 := max_lt hp (by linarith [max_lt ha one_pos])
  have haq : a < q := lt_max_of_lt_right (by linarith [le_max_left a 0])
  filter_upwards [Ioi_mem_nhds (klBer_ne_top (p := p) ⟨hq0, hq1⟩).lt_top] with c hc
  exact haq.trans_le ((le_klUpper_iff ⟨le_max_left _ _, hq1.le⟩).2 (le_of_lt hc))

/-- **Pinsker bound on the upper confidence level**: the KL-UCB index is at most the Hoeffding
index, `U(p, c) ≤ min 1 (p + √(c / 2))`. -/
theorem klUpper_le_min (hp : p ∈ Set.Icc 0 1) (c : ℝ≥0) :
    klUpper p c ≤ min 1 (p + √((c : ℝ) / 2)) := by
  have hU := klUpper_mem_Icc hp.2 c
  refine le_min hU.2 ?_
  have h := (ofReal_two_mul_sq_le_klBer hp ⟨hp.1.trans hU.1, hU.2⟩).trans (klBer_klUpper_le hp.2 c)
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
  have : klUpper p c - p ≤ √((c : ℝ) / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- For `p ≤ 1`, `r ≤ klUpper p c` if and only if `r ≤ p`, or `r ≤ 1` and `d(p, r) ≤ c`. -/
theorem le_klUpper_iff_of_le_one (hp : p ≤ 1) :
    r ≤ klUpper p c ↔ r ≤ p ∨ r ≤ 1 ∧ klBer p r ≤ c := by
  rcases le_or_gt r p with hrp | hrp
  · exact iff_of_true (hrp.trans (klUpper_mem_Icc hp c).1) (Or.inl hrp)
  rw [or_iff_right hrp.not_ge]
  refine ⟨fun h ↦ ?_, fun h ↦ (le_klUpper_iff ⟨hrp.le, h.1⟩).2 h.2⟩
  have hr1 := h.trans (klUpper_mem_Icc hp c).2
  exact ⟨hr1, (le_klUpper_iff ⟨hrp.le, hr1⟩).1 h⟩

/-- For every real `p`, if `r ≤ klUpper p c` then `r ≤ p`, or `r ≤ 1` and `d(p, r) ≤ c`. For
`p ≤ 1` this is one direction of `LMLExplore.le_klUpper_iff_of_le_one`; for `p > 1`,
`klUpper p c = 0 < p`. -/
theorem le_or_klBer_le_of_le_klUpper (h : r ≤ klUpper p c) : r ≤ p ∨ r ≤ 1 ∧ klBer p r ≤ c := by
  rcases le_or_gt p 1 with hp | hp
  · exact (le_klUpper_iff_of_le_one hp).1 h
  · rw [klUpper_of_one_lt hp] at h
    exact Or.inl (h.trans (zero_le_one.trans hp.le))

/-- For `p ∈ [0, 1]` and `q < 1`, if the upper confidence level `U(p, c)` is at most `q`, then
`c ≤ d(p, q)`. The hypothesis `q < 1` is needed: `U(p, c) ≤ 1` always holds. -/
theorem le_klBer_of_klUpper_le (hp : p ∈ Set.Icc 0 1) (hq : q < 1) (h : klUpper p c ≤ q) :
    c ≤ klBer p q := by
  have hpq : p ≤ q := (klUpper_mem_Icc hp.2 c).1.trans h
  by_contra! hlt
  -- `d(p, ·)` is below `c` on a right neighbourhood of `q`
  have h_ev : ∀ᶠ q' in 𝓝[>] q, klBer p q' < c :=
    (tendsto_klBer_nhdsGT hp hpq hq).eventually (gt_mem_nhds hlt)
  obtain ⟨q', hq'c, hq'I⟩ := (h_ev.and (Ioo_mem_nhdsGT hq)).exists
  have hq'U : q' ≤ klUpper p c := (le_klUpper_iff ⟨hpq.trans hq'I.1.le, hq'I.2.le⟩).2 hq'c.le
  linarith [hq'I.1]

/-- The upper confidence level is jointly measurable in `(p, c)`. -/
theorem measurable_klUpper : Measurable (Function.uncurry klUpper) := by
  refine measurable_of_Ici fun r ↦ ?_
  have h : Function.uncurry klUpper ⁻¹' Set.Ici r =
      {x | x.1 ≤ 1} ∩ ({x | r ≤ x.1} ∪ {x | r ≤ 1} ∩ {x | klBer x.1 r ≤ x.2}) ∪
        {x | 1 < x.1} ∩ {_x | r ≤ 0} := by
    ext ⟨p, c⟩
    simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_Ici, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    rcases le_or_gt p 1 with hp | hp
    · simp [le_klUpper_iff_of_le_one hp, hp, hp.not_gt]
    · simp [klUpper_of_one_lt hp, hp, hp.not_ge]
  rw [h]
  exact ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le measurable_const measurable_fst).union ((MeasurableSet.const _).inter
      (measurableSet_le (measurable_fst.klBer measurable_const) measurable_snd)))).union
    ((measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.const _))

@[fun_prop]
theorem _root_.Measurable.klUpper {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ}
    {g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ klUpper (f x) (g x) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    measurable_klUpper.comp (hf.prodMk hg)

/-! ### The lower confidence level -/

/-- The **lower confidence level** `L(p, c) = min {q ∈ [0, p] | d(p, q) ≤ c}`: the smallest mean
`q ≤ p` of a Bernoulli law within relative entropy `c` of the Bernoulli law of mean `p`. Since
`d(1 - p, 1 - q) = d(p, q)`, it is the reflection `1 - U(1 - p, c)` of the upper confidence level,
which we take as its definition. For `p ≥ 0` the minimum is attained
(`LMLExplore.klLower_mem_Icc`, `LMLExplore.klBer_klLower_le`, `LMLExplore.klLower_le_iff`). -/
noncomputable def klLower (p : ℝ) (c : ℝ≥0∞) : ℝ := 1 - klUpper (1 - p) c

theorem klLower_def (p : ℝ) (c : ℝ≥0∞) : klLower p c = 1 - klUpper (1 - p) c := (rfl)

/-- For `p ≥ 0`, the lower confidence level lies in `[0, p]`. -/
theorem klLower_mem_Icc (hp : 0 ≤ p) (c : ℝ≥0∞) : klLower p c ∈ Set.Icc 0 p := by
  have h := klUpper_mem_Icc (p := 1 - p) (by linarith) c
  rw [klLower_def]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- For `p ≥ 0`, the lower confidence level is at relative entropy at most `c` from `p`:
`d(p, L(p, c)) ≤ c`. -/
theorem klBer_klLower_le (hp : 0 ≤ p) (c : ℝ≥0∞) : klBer p (klLower p c) ≤ c := by
  rw [klLower_def, ← klBer_one_sub_one_sub, sub_sub_cancel]
  exact klBer_klUpper_le (by linarith) c

/-- **Characterization of the lower confidence level**: a point `q ∈ [0, p]` is at least
`klLower p c` if and only if `d(p, q) ≤ c`. -/
theorem klLower_le_iff (hq : q ∈ Set.Icc 0 p) : klLower p c ≤ q ↔ klBer p q ≤ c := by
  rw [klLower_def, sub_le_comm, le_klUpper_iff ⟨by linarith [hq.2], by linarith [hq.1]⟩,
    klBer_one_sub_one_sub]

/-- For `p < 0`, the set defining `klLower p c` is empty and `klLower p c = 1`. -/
theorem klLower_of_neg (hp : p < 0) (c : ℝ≥0∞) : klLower p c = 1 := by
  rw [klLower_def, klUpper_of_one_lt (by linarith), sub_zero]

/-- The lower confidence level is monotone in `p` and antitone in the level `c`. -/
theorem klLower_mono {p p' : ℝ} (hp : 0 ≤ p) (hpp' : p ≤ p') (hc : c ≤ c') :
    klLower p c' ≤ klLower p' c := by
  rw [klLower_def, klLower_def]
  exact sub_le_sub_left (klUpper_mono (by linarith) (by linarith) hc) 1

/-- The lower confidence level is antitone in the level `c`, for every real `p`. -/
theorem antitone_klLower (p : ℝ) : Antitone (klLower p) := fun c c' hc ↦ by
  rw [klLower_def, klLower_def]
  exact sub_le_sub_left (monotone_klUpper _ hc) 1

/-- `L(p, 0) = p`. -/
@[simp]
theorem klLower_zero (hp : p ∈ Set.Icc 0 1) : klLower p 0 = p := by
  rw [klLower_def, klUpper_zero ⟨by linarith [hp.2], by linarith [hp.1]⟩, sub_sub_cancel]

/-- `L(0, c) = 0`. -/
@[simp]
theorem klLower_zero_left (c : ℝ≥0∞) : klLower 0 c = 0 := by
  rw [klLower_def, sub_zero, klUpper_one_left, sub_self]

/-- `L(p, ∞) = 0` for `0 ≤ p`. -/
@[simp]
theorem klLower_top (hp : 0 ≤ p) : klLower p ∞ = 0 := by
  rw [klLower_def, klUpper_top (by linarith), sub_self]

/-- **Pinsker bound on the lower confidence level**: the lower KL confidence level is at least the
Hoeffding one, `max 0 (p - √(c / 2)) ≤ L(p, c)`. -/
theorem max_le_klLower (hp : p ∈ Set.Icc 0 1) (c : ℝ≥0) :
    max 0 (p - √((c : ℝ) / 2)) ≤ klLower p c := by
  have h := klUpper_le_min (p := 1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩ c
  rw [klLower_def]
  exact max_le (by linarith [h.trans (min_le_left _ _)]) (by linarith [h.trans (min_le_right _ _)])

/-- The lower confidence level is jointly measurable in `(p, c)`. -/
theorem measurable_klLower : Measurable (Function.uncurry klLower) :=
  measurable_const.sub ((measurable_const.sub measurable_fst).klUpper measurable_snd)

@[fun_prop]
theorem _root_.Measurable.klLower {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ}
    {g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ klLower (f x) (g x) :=
  measurable_const.sub ((measurable_const.sub hf).klUpper hg)

end LMLExplore
