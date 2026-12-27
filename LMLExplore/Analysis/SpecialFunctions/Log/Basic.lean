/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LMLExplore.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub

/-!
# Elementary bounds on the real logarithm

## Main statements

* `Real.min_one_le_two_mul_log_one_add`: `min 1 u ≤ 2 log (1 + u)` for `u ≥ 0`.
* `Real.abs_log_one_add_le_log_two`: `|log (1 + x)| ≤ log 2` for `|x| ≤ 1 / 2`.
* `Real.sub_sq_le_log_one_add`, `Real.log_one_add_le_sub_sq_div_two_mul_one_add`: the quadratic
  bounds `x - x² ≤ log (1 + x)` for `x ≥ -1 / 2` and `log (1 + x) ≤ x - x² / (2 (1 + Y))` for
  `-1 < x ≤ Y` and `0 ≤ Y`, which linearize logarithmic losses and log-wealths in online learning
  [Ora, Example 7.39, §13.7].
* `Real.sub_sq_le_log_one_add_of_abs_le`: `x - b² ≤ log (1 + x)` for `|x| ≤ b ≤ 1 / 2`.
* `Real.one_add_le_exp_sub_sq_div_two_mul_one_add`: the exponential form
  `1 + x ≤ exp (x - x² / (2 (1 + Y)))` of the upper bound, for every `x ≤ Y` with `0 ≤ Y`.
* `Real.abs_log_one_add_sub_sub_sq_div_two_le`: the expansion of order two, `log (1 + x)` differs
  from `x - x² / 2` by at most `2 |x|³` for `|x| ≤ 1 / 2`.
* `Real.monotoneOn_log_one_add_mul_log_sq`: `x ↦ log (1 + x log² x)` is monotone on `[1, ∞)`.
* `Real.log_natCast_le_log_natCast`: `log` is monotone on natural numbers.
* `Real.one_le_log_natCast_of_three_le`: `1 ≤ log n` for a natural number `n ≥ 3`.
* `Real.one_le_log_mul`: `1 ≤ log (x y)` for `x ≥ e` and `y ≥ 1`.
* `Real.log_div_rpow_le_exp_neg_one`: `log x / x ^ p ≤ 1 / e` for `x ≥ 1` and `p ≥ 1`.
* `Real.log_le_rpow_div_exp_one_mul`: `log y ≤ y ^ γ / (e γ)` for `y ≥ 0` and `γ > 0`, Mathlib's
  `Real.log_le_rpow_div` sharpened by the factor `e`.
* `Real.log_le_of_le_mul_sq_log`: if `1 ≤ y ≤ M log² y`, then
  `log y ≤ (8 / 5) log (4 M)`. It bounds the logarithm in the self-bounding inequality
  `Real.le_of_le_sqrt_mul_add`.
* `Real.monotone_log_two_mul_mul_add_one`: `n ↦ log (2 n (n + 1))` is monotone on `ℕ`.
* `Real.add_two_le_two_mul_add_two_mul_log_two_div`: `δ + 2 ≤ 2 δ + 2 log (2 / δ)` for `δ > 0`.
* `Real.log_natCast_mul_add_one_le`: `log (k m (k m + 1)) ≤ δ k + 2 log m + 2 δ + 2 log (2 / δ)`
  for natural numbers `k, m` and `δ > 0`.
* `Real.tendsto_log_one_add_mul_log_sq_div_log_atTop`: `log (1 + x log² x) / log x → 1` as
  `x → ∞`.
* `Real.eventually_lt_mul_log_of_tendsto_div_log`: if `g n / log n → D` and `D < c`, then
  eventually `g n < c log n`.
* `Real.eventually_mul_log_add_one_add_le_mul_log`: for `r < c`, eventually
  `r log (n + 1) + C ≤ c log n`.
* `Real.tendsto_div_add_div_log`: if `L n / log n → 1`, then `(L n / D + K) / log n → 1 / D`.
* `Real.tendsto_add_mul_add_sqrt_add_one_div_log`: if `L n / log n → 1`, then
  `(K + D (L n + √(b L n) + 1)) / log n → D`.
* `Real.eventually_le_mul_log_of_forall_le_add_mul_add_sqrt_add_one`: if for every `ε ∈ (0, Δ)`,
  `x n ≤ K_ε + C / (Δ - ε)² (L n + √(b L n) + 1)` and `L n / log n → 1`, then eventually
  `x n ≤ c log n` for every `c > C / Δ²`.
* `Real.tendsto_natCeil_sub_div_log`: if `f n / log n → ∞`, then `⌈f n - c⌉₊ / log n → ∞`.
* `Real.tendsto_log_add_one_div_natCast`: if `u n / n` converges, for a nonnegative sequence `u`,
  then `log (u n + 1) / n → 0`.
* `Real.mul_log_add_lt`: `a log x + b < x` as soon as `x ≥ 2 a log (2 a) + 2 b`, for `a, x > 0`.
* `Real.exists_forall_mul_log_one_add_le`: for every real `a` and every `ε > 0`, there is `K` with
  `a log (1 + x) ≤ ε x + K` for all `x ≥ 0`.
* `Real.log_one_add_div`: `log (1 + y / x) = log (x + y) - log x` for `x ≠ 0` and `x + y ≠ 0`.
* `Real.log_one_add_sq_le_two_mul_log_add_one`: `log (1 + z²) ≤ 2 log (z + 1)` for `z ≥ 0`.
* `Real.log_add_one_le_two_mul_log_one_add`: `log m + 1 ≤ 2 log (1 + m)` for `m > 0`.
* `Real.one_le_add_half_mul_log_one_add_inv`: `1 ≤ (x + 1 / 2) log (1 + 1 / x)` for `x > 0`.
* `Real.one_add_mul_log_one_add_sub_sub_mul_log_nonpos`:
  `(1 + t) log (1 + t) - t - t log (1 + t / 2) ≤ 0` for `t ≥ 0`.
* `Real.sq_div_two_mul_one_add_div_three_le_one_add_mul_log_one_add_sub`: Bennett's function
  `h u = (1 + u) log (1 + u) - u` is at least `u ^ 2 / (2 (1 + u / 3))` for `u ≥ 0`. It turns
  Bennett's form `exp (-(v / b ^ 2) h (b ε / v))` of a tail bound into Bernstein's form
  `exp (-ε ^ 2 / (2 (v + b ε / 3)))`.
* `Real.add_one_mul_log_sub_le_one`: `(y + 1) log (y + 1) - y log y - log (y + 1 / 2) ≤ 1` for
  `y ≥ 0`, and its consequence `Real.mul_log_sub_mul_log_le_log_add_one`:
  `m log m - (m - 1) log (m - 1) ≤ log m + 1` for `m ≥ 1`.
* `Real.log_div_le_log_one_div_add_log`: `log (x / δ) ≤ log (1 / δ) + log x` for `δ ∈ (0, 1]`.
* `Real.log_sub_log_le_log_of_le_mul`: `log a - log b ≤ log M` for `0 < a ≤ M b` and `M > 0`.
* `Real.natCeil_log_inv_one_sub_add_one_le`: `⌈log (1 - γ)⁻¹⌉₊ + 1 ≤ 2 log (e / (1 - γ))` for
  `0 ≤ γ < 1`.
* `Real.natFloor_log_div_log_div_sub_one_add_one_le_natCeil_mul_log`:
  `⌊log y / log (δ / (δ - 1))⌋₊ + 1 ≤ ⌈δ log y⌉₊` for `δ > 1` and `y > 1`.
* `Real.exists_lt_natFloor_log_div_log_add_one_pow_near`: for `c > 1` and `1 ≤ x ≤ y`, there is
  `k < ⌊log y / log c⌋₊ + 1` with `c ^ k ≤ x < c ^ (k + 1)`.
* `Real.mul_exp_neg_log_div_le`: `c exp (-log (x / δ)) ≤ δ / n` for `c n ≤ x`, the count of
  confidence levels in union bounds over `n` events.
* `Real.mul_exp_neg_log_div_le_of_nonneg`: `c exp (-log (c / δ)) ≤ δ` for `c ≥ 0` and `δ > 0`,
  the level `log (c / δ)` of a union bound over `c` events with tail bounds `exp (-x)`.
* `Real.eventually_log_le_mul_of_isBigO`: if `r n = O(n ^ p)`, then `log (r n) ≤ ε n` for all
  large `n`, for every `ε > 0`.
* `Real.tendsto_log_one_div_nhdsGT_zero`: `log (1 / x) → ∞` as `x → 0⁺`.
* `Real.tendsto_log_natCast_add_one_div_natCast`: `log (n + 1) / n → 0` as `n → ∞`.
* `Real.tendsto_log_natCast_mul_add_one_div_natCast`: `log (n (n + 1)) / n → 0` as `n → ∞`.
* `Real.tendsto_log_natFloor_log_div_log`: `log ⌊log n⌋₊ / log n → 0` as `n → ∞`.
* `Real.exists_eventually_exists_add_le_mul_and_forall_ofReal_lt_mul`: for `1 < κ c` and a small
  enough `ε > 0`, for all small enough `δ` the thresholds `(1 + ε) log (1 / δ) + ε T` are below
  `κ T` from a round `N ≤ c log (1 / δ)` on.
* `Real.eventually_exists_add_le_mul_and_forall_ofReal_add_lt_mul`: for `1 < κ c` and
  `f T = o(T)` from above, for all small enough `δ` the thresholds `log (1 / δ) + f T` are below
  `κ T` from a round `N ≤ c log (1 / δ)` on.
* `Real.eventually_exists_add_le_mul_and_forall_add_le_mul`: its form in `ℝ` with a constant, for
  all small enough `δ`, `log (1 / δ) + K ≤ κ T` from a round `N ≤ c log (1 / δ)` on.
* `Real.sum_div_max_one_le_three_mul_log`: the logarithmic sum bound. If `0 ≤ u k ≤ max 1 (U k)`
  for every `k < n`, where `U k = ∑_{i < k} u i`, then
  `∑_{k < n} u k / max 1 (U k) ≤ 3 log (U n + 1)`. It is the logarithmic counterpart of the
  doubling bound `Real.sum_div_sqrt_max_one_le`: it sums the ratios of what is collected at a
  step to what was collected before it, as the visit counts in the sample complexity analysis of
  RF-Express [MDJKLV21].
* `Real.sum_div_max_one_le_four_mul_log`: the form of [MDJKLV21, Lemma 9], for `u k ∈ [0, 1]`
  and with the constant `4`.
* `Real.sum_log_add_one_le_card_mul_log`: Jensen's inequality
  `∑_{i ∈ s} log (x i + 1) ≤ #s log ((∑_{i ∈ s} x i) / #s + 1)` for nonnegative `x i`.
* `Real.abs_log_one_add_mul_le`: `|log (1 + δ t)| ≤ log (1 + t)` for `t ≥ 0` and `δ ∈ [0, 1]`.
* `Real.hasDerivAt_log_one_add_mul`, `Real.hasDerivAt_log_one_sub_mul`: the derivatives
  `c / (1 + c y)` and `-c / (1 - c y)` of `y ↦ log (1 ± c y)`.
* `Real.log_one_add_two_mul_sub_log_one_sub_two_mul_le`:
  `log (1 + 2 x) - log (1 - 2 x) ≤ 4 x + 32 x³ / 3` for `0 ≤ x` with `8 x² ≤ 1`. It bounds the
  binary relative entropy near `1 / 2`.
* `Real.two_mul_le_log_one_add_sub_log_one_sub`: `2 x ≤ log (1 + x) - log (1 - x)` for
  `0 ≤ x < 1`, the first term of the series of `log ((1 + x) / (1 - x))`.
* `Real.neg_four_div_three_mul_sq_le_log_one_add_add_log_one_sub`:
  `-(4 / 3) x² ≤ log (1 + x) + log (1 - x)` for `|x| ≤ 1 / 2`. With the previous bound, it gives
  the expected logarithm of the two-valued variable `1 ± x`.
* `Real.mul_max_sub_one_div_le_max_log`, `Real.max_neg_log_le_mul_max_one_sub_div`: bounds on the
  positive and negative parts of `log (1 - t + t x)` by `t (x - 1)⁺ / (1 + t (x - 1)⁺)` and
  `t (1 - x)⁺ / (1 - t)`, for `x ≥ 0` and `t ∈ [0, 1)`, from `1 - 1 / y ≤ log y ≤ y - 1`. As
  `t → 0`, they compare the derivative of an expected logarithm along a segment with the
  positive and negative parts of `x - 1`.
* `Real.tendsto_sub_one_sub_log_atTop`, `Real.tendsto_sub_one_sub_log_nhdsGT_zero`:
  `t - 1 - log t → ∞` as `t → ∞` and as `t → 0⁺`. The divergences of the Poisson and gamma
  families are multiples of this function of a ratio of means.
* `Real.min_abs_log_sq_div_nine_le_log`: `min (|log t|, (log t)²) / 9 ≤ log ((2 + t + t⁻¹) / 4)`
  for `t > 0` [LRR25, (4.5)], and `Real.min_abs_log_sub_sq_div_nine_le_log_add_log`, its form at
  `t = a / b`: `min (|u|, u²) / 9 ≤ log (m / a) + log (m / b)` for `a, b > 0`, with
  `u = log a - log b` and `m = (a + b) / 2`. Applied to the densities of two measures and of their
  midpoint, it bounds `∫ min (|u|, u²) / 9 ∂Q` by their description gains under `Q`
  [LRR25, proof of Corollary 4.10].
* `Real.le_add_mul_log_sub_mul_log_of_forall_le`: if `L + log ((1 - ρ) / ρ) + m log ρ ≤ D` for
  every `ρ ∈ (0, 1)` and `m ≥ 1`, then `L ≤ D + m log m - (m - 1) log (m - 1)`: the optimization
  over `ρ` of the bounds of [Ram26, proof of Proposition 4.7].

## Implementation notes

The two forms of [LRR25, (4.5)] are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `42b67fac04b5`, and
`Real.le_add_mul_log_sub_mul_log_of_forall_le` and `Real.mul_log_sub_mul_log_le_log_add_one` from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.

`Real.log_one_add_le_sub_sq_div_two_mul_one_add` and
`Real.one_add_le_exp_sub_sq_div_two_mul_one_add` are adapted from
`EValuesResearch/ForLMLExplore/Analysis/SpecialFunctions/Log/Basic.lean`, and
`Real.abs_log_one_add_sub_sub_sq_div_two_le` from
`EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean`, in `RemyDegenne/evalues_research`
at commit `6db2ef6`.

`Real.mul_max_sub_one_div_le_max_log` and `Real.max_neg_log_le_mul_max_one_sub_div` are adapted
from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Duality.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `ba7355f`.

`Real.exists_forall_mul_log_one_add_le` generalizes a lemma on `2 log (1 + x)` of
`EValuesResearch/ForLMLExplore/EValues/EDetector/LogDelay.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, proof of Theorem 14.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
* [Ora] F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213v10.
* [MDJKLV21] P. Ménard, O. D. Domingues, A. Jonsson, E. Kaufmann, E. Leurent and M. Valko, *Fast
  active learning for pure exploration in reinforcement learning*, ICML 2021, Lemma 9.
* [EV26] A. Essakine and C. Vernade, *Tight sample complexity bounds for entropic best policy
  identification*, COLT 2026, arXiv:2605.13717, Lemma 28.
* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open Filter Topology

open scoped NNReal ENNReal

namespace Real

/-- For `u ≥ 0`, `min 1 u ≤ 2 log (1 + u)`. -/
theorem min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) : min 1 u ≤ 2 * log (1 + u) := by
  have hpos : 0 < u + 2 := by linarith
  have h : min 1 u ≤ 2 * (2 * u / (u + 2)) := by
    rw [show 2 * (2 * u / (u + 2)) = 4 * u / (u + 2) by ring, le_div_iff₀ hpos]
    rcases le_total u 2 with hu2 | hu2
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right 1 u) hpos.le,
        mul_nonneg hu (sub_nonneg.2 hu2)]
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 u) hpos.le]
  linarith [le_log_one_add_of_nonneg hu]

/-- For `|x| ≤ 1 / 2`, `|log (1 + x)| ≤ log 2`. -/
theorem abs_log_one_add_le_log_two {x : ℝ} (hx : |x| ≤ 1 / 2) : |log (1 + x)| ≤ log 2 := by
  have hx' := abs_le.1 hx
  refine abs_le.2 ⟨?_, log_le_log (by linarith) (by linarith)⟩
  rw [← log_inv, ← one_div]
  exact log_le_log (by norm_num) (by linarith)

/-- The derivative of `y ↦ log (1 + y) + p y` at `y > -1`, for `p` with derivative `q` at `y`. -/
private lemma hasDerivAt_log_one_add_add {p : ℝ → ℝ} {q y : ℝ} (hp : HasDerivAt p q y)
    (hy : -1 < y) : HasDerivAt (fun z ↦ log (1 + z) + p z) ((1 + y)⁻¹ + q) y := by
  have h := ((hasDerivAt_id y).const_add 1).log (by simp; linarith)
  exact (h.add hp).congr_deriv (by simp [one_div])

/-- **A quadratic lower bound on `log (1 + x)`**: `x - x² ≤ log (1 + x)` for `x ≥ -1 / 2`.

It bounds below the log-wealth `log (1 + β c)` of a bettor who stakes a fraction `|β| ≤ 1 / 2`
of their wealth on a coin `c ∈ [-1, 1]`, as in [Ora, §13.7], which states it for `|x| ≤ 1 / 2`. -/
theorem sub_sq_le_log_one_add {x : ℝ} (hx : -1 / 2 ≤ x) : x - x ^ 2 ≤ log (1 + x) := by
  rcases le_or_gt 0 x with h0 | h0
  · -- `x - x² ≤ 2 x / (x + 2) ≤ log (1 + x)`
    refine le_trans ?_ (le_log_one_add_of_nonneg h0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (sq_nonneg x)]
  -- `y ↦ log (1 + y) - y + y²` decreases on `[-1 / 2, 0]`, its derivative `y (1 + 2 y) / (1 + y)`
  -- being nonpositive there
  have hd : ∀ y ∈ Set.uIcc x 0, HasDerivAt (fun z ↦ -(log (1 + z) + (z ^ 2 - z)))
      (-((1 + y)⁻¹ + (2 * y - 1))) y := fun y hy ↦
    (hasDerivAt_log_one_add_add (p := fun z ↦ z ^ 2 - z)
      (((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).congr_deriv (by simp))
      (by rw [Set.uIcc_of_le h0.le] at hy; linarith [hy.1])).neg
  have h := LMLExplore.apply_le_apply_of_hasDerivAt_of_nonneg_of_nonpos
    (f := fun z ↦ -(log (1 + z) + (z ^ 2 - z)))
    (f' := fun y ↦ -((1 + y)⁻¹ + (2 * y - 1))) (x := x) (x₀ := 0)
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (Set.uIoo_subset_uIcc_self hy))
    (fun y hy ↦ by
      have h1 : 0 < 1 + y := by linarith [hy.1]
      rw [show -((1 + y)⁻¹ + (2 * y - 1)) = -(y * (1 + 2 * y)) / (1 + y) by field_simp; ring]
      exact div_nonneg (by nlinarith [hy.1, hy.2]) h1.le)
    (fun y hy ↦ absurd (hy.1.trans hy.2) h0.not_gt)
  simp only [add_zero, log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self, neg_zero, neg_add_rev, neg_sub] at h
  linarith

/-- For `|x| ≤ b ≤ 1 / 2`, `x - b² ≤ log (1 + x)`. -/
theorem sub_sq_le_log_one_add_of_abs_le {x b : ℝ} (hx : |x| ≤ b) (hb : b ≤ 1 / 2) :
    x - b ^ 2 ≤ log (1 + x) := by
  have hx' := abs_le.1 hx
  linarith [sub_sq_le_log_one_add (x := x) (by linarith), sq_le_sq' hx'.1 hx'.2]

/-- **A quadratic upper bound on `log (1 + x)`**: `log (1 + x) ≤ x - x² / (2 (1 + Y))` for
`-1 < x ≤ Y` and `0 ≤ Y`.

At `Y = 1`, the bound `log (1 + x) ≤ x - x² / 4` turns exp-concavity into the quadratic lower bound
on the losses that the Online Newton Step uses [Ora, Example 7.39]. -/
theorem log_one_add_le_sub_sq_div_two_mul_one_add {x Y : ℝ} (hY : 0 ≤ Y) (hx : -1 < x)
    (hxY : x ≤ Y) : log (1 + x) ≤ x - x ^ 2 / (2 * (1 + Y)) := by
  -- `y ↦ log (1 + y) + y² / (2 (1 + Y)) - y` has derivative `-y (Y - y) / ((1 + y) (1 + Y))`: it
  -- increases on `(-1, 0]` and decreases on `[0, Y]`, so it is at most its value `0` at `0`
  have hd (y : ℝ) (hy : -1 < y) : HasDerivAt (fun z ↦ log (1 + z) + (z ^ 2 / (2 * (1 + Y)) - z))
      (-(y * (Y - y)) / ((1 + y) * (1 + Y))) y := by
    have hy' : 1 + y ≠ 0 := by linarith
    refine (hasDerivAt_log_one_add_add (p := fun z ↦ z ^ 2 / (2 * (1 + Y)) - z)
      (((hasDerivAt_pow 2 y).div_const _).sub (hasDerivAt_id y)) hy).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hx₀ (y : ℝ) (hy : y ∈ Set.uIcc x 0) : -1 < y := by
    rcases Set.mem_uIcc.1 hy with hy | hy <;> linarith [hy.1]
  have h := LMLExplore.apply_le_apply_of_hasDerivAt_of_nonneg_of_nonpos
    (f := fun z ↦ log (1 + z) + (z ^ 2 / (2 * (1 + Y)) - z))
    (f' := fun y ↦ -(y * (Y - y)) / ((1 + y) * (1 + Y))) (x := x) (x₀ := 0)
    (fun y hy ↦ (hd y (hx₀ y hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (hx₀ y (Set.uIoo_subset_uIcc_self hy)))
    (fun y hy ↦ div_nonneg (by nlinarith [hy.1, hy.2]) (by nlinarith [hy.1, hy.2]))
    (fun y hy ↦ div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.1, hy.2])
      (by nlinarith [hy.1, hy.2]))
  simp only [add_zero, log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h
  linarith

/-- **A quadratic upper bound on `1 + x` in exponential form**:
`1 + x ≤ exp (x - x² / (2 (1 + Y)))` for `x ≤ Y` and `0 ≤ Y`. -/
theorem one_add_le_exp_sub_sq_div_two_mul_one_add {x Y : ℝ} (hY : 0 ≤ Y) (hxY : x ≤ Y) :
    1 + x ≤ exp (x - x ^ 2 / (2 * (1 + Y))) := by
  rcases le_or_gt x (-1) with hx | hx
  · exact (by linarith : 1 + x ≤ 0).trans (exp_pos _).le
  · exact (log_le_iff_le_exp (by linarith)).1
      (log_one_add_le_sub_sq_div_two_mul_one_add hY hx hxY)

/-- **The expansion of order two of `log (1 + x)`**: for `|x| ≤ 1 / 2`, `log (1 + x)` differs from
`x - x² / 2` by at most `2 |x|³`. -/
theorem abs_log_one_add_sub_sub_sq_div_two_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at h
  have h' : log (1 + x) - (x - x ^ 2 / 2) = -x + x ^ 2 / 2 + log (1 + x) := by ring
  rw [h']
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [pow_nonneg (abs_nonneg x) 3]

/-- The function `x ↦ log (1 + x log² x)` is monotone on `[1, ∞)`. It is the logarithm of the
exploration function `f(x) = 1 + x log² x` of the asymptotically optimal UCB and KL-UCB
algorithms. -/
theorem monotoneOn_log_one_add_mul_log_sq :
    MonotoneOn (fun x ↦ log (1 + x * log x ^ 2)) (Set.Ici 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hx0 : 0 ≤ log x := log_nonneg hx
  have hlog : log x ≤ log y := log_le_log (by linarith) hxy
  have hy0 : 0 ≤ y := by linarith
  dsimp only
  gcongr

/-- The logarithm is monotone on natural numbers, including `0` where `log 0 = 0 = log 1`. -/
theorem log_natCast_le_log_natCast {m n : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_natCast_nonneg n
  · exact log_le_log (by positivity) (by exact_mod_cast h)

/-- The logarithm of a natural number `n ≥ 3` is at least `1`, since `exp 1 < 3`. -/
theorem one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_three]

/-- `1 ≤ log (x y)` for `x ≥ e` and `y ≥ 1`.

Adapted from the formalization in the paper project RemyDegenne/Essakine2026Tight (same author),
file `ForLMLExplore/Analysis/SpecialFunctions/Log/SelfBounding.lean`. -/
theorem one_le_log_mul {x y : ℝ} (hx : exp 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ log (x * y) := by
  have hx0 : 0 < x := (exp_pos 1).trans_le hx
  exact (le_log_iff_exp_le (mul_pos hx0 (by linarith))).2
    (hx.trans (le_mul_of_one_le_right hx0.le hy))

/-- The function `n ↦ log (2 n (n + 1))` on `ℕ` is monotone. It is the boundary of the
sub-Gaussian, two-tailed form of the time-uniform deviation bound of [LS, Lemma 33.8]: Lattimore
and Szepesvári state that lemma for unit-variance Gaussians with the boundary `log (n (n + 1))`,
and the factor `2` accounts for the two tails. -/
theorem monotone_log_two_mul_mul_add_one : Monotone fun n : ℕ ↦ log (2 * n * (n + 1)) := by
  intro n m hnm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using log_natCast_nonneg (2 * m * (m + 1))
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    exact log_le_log (by positivity) (by gcongr)

/-- For `δ > 0`, `δ + 2 ≤ 2 δ + 2 log (2 / δ)`, that is, `log (2 / δ) ≥ 1 - δ / 2`. -/
theorem add_two_le_two_mul_add_two_mul_log_two_div {δ : ℝ} (hδ : 0 < δ) :
    δ + 2 ≤ 2 * δ + 2 * log (2 / δ) := by
  -- `log x ≥ 1 - 1 / x` at `x = 2 / δ`
  have h := one_sub_inv_le_log_of_pos (by positivity : 0 < 2 / δ)
  rw [inv_div] at h
  linarith

/-- For natural numbers `k, m` and `δ > 0`, `log (k m (k m + 1))` is at most
`δ k + 2 log m + 2 δ + 2 log (2 / δ)`: the logarithm grows sublinearly in the number `k` of
blocks of `m` terms. -/
theorem log_natCast_mul_add_one_le (k m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    log (((k * m : ℕ) : ℝ) * ((k * m : ℕ) + 1)) ≤
      δ * k + (2 * log m + (2 * δ + 2 * log (2 / δ))) := by
  have h0 := add_two_le_two_mul_add_two_mul_log_two_div hδ
  have hδk : 0 ≤ δ * k := by positivity
  have hlogm := log_natCast_nonneg m
  rcases Nat.eq_zero_or_pos (k * m) with hkm | hkm
  · rw [hkm, Nat.cast_zero, zero_mul, log_zero]
    linarith
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_right hkm
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_left hkm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : (0 : ℝ) < k * m := by positivity
  push_cast
  -- both factors `k m` and `k m + 1` are at most `(k + 1) m`
  have h1 : log (k * m) ≤ log (k + 1) + log m := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hkm (by nlinarith)
  have h2 : log (k * m + 1) ≤ log (k + 1) + log m := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by nlinarith)
  -- `log (k + 1) ≤ δ (k + 1) / 2 - 1 + log (2 / δ)`, from `log x ≤ x - 1`
  have h3 : log (k + 1) ≤ δ * (k + 1) / 2 - 1 + log (2 / δ) := by
    have hB : log (k + 1) = log (δ * (k + 1) / 2) + log (2 / δ) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [hB]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < δ * (k + 1) / 2)]
  rw [log_mul hkm.ne' (by positivity)]
  linarith

/-- `log (1 + x log² x) / log x → 1` as `x → ∞`: the exploration level `log f(x)` of the
asymptotically optimal UCB and KL-UCB algorithms, with `f(x) = 1 + x log² x`, is asymptotically
`log x`. -/
theorem tendsto_log_one_add_mul_log_sq_div_log_atTop :
    Tendsto (fun x ↦ log (1 + x * log x ^ 2) / log x) atTop (𝓝 1) := by
  have h_rem : Tendsto (fun x ↦ 1 + (log 2 + 2 * log (log x)) / log x) atTop (𝓝 1) := by
    have h_div : Tendsto (fun y ↦ log y / y) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h := ((tendsto_const_nhds (x := log 2)).div_atTop tendsto_log_atTop).add
      ((h_div.comp tendsto_log_atTop).const_mul 2)
    simpa [add_div, mul_div_assoc] using h.const_add 1
  -- For `x ≥ e`, `log x ≤ log (1 + x log² x) ≤ log (2 x log² x) = log 2 + log x + 2 log log x`.
  have h_large : ∀ᶠ x in atTop, 1 ≤ x ∧ 1 ≤ log x := by
    filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    have hx0 : 0 < x := (exp_pos 1).trans_le hx
    exact ⟨(one_le_exp zero_le_one).trans hx, (le_log_iff_exp_le hx0).mpr hx⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rem ?_ ?_
  · filter_upwards [h_large] with x ⟨hx1, hlog⟩
    have hsq : 1 ≤ log x ^ 2 := one_le_pow₀ hlog
    rw [le_div_iff₀ (by linarith), one_mul]
    exact log_le_log (by linarith) (by nlinarith)
  · filter_upwards [h_large] with x ⟨hx1, hlog⟩
    have hsq : 1 ≤ log x ^ 2 := one_le_pow₀ hlog
    have hL : log (1 + x * log x ^ 2) ≤ log 2 + log x + 2 * log (log x) := by
      calc log (1 + x * log x ^ 2) ≤ log (2 * x * log x ^ 2) :=
        log_le_log (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith)])
      _ = log 2 + log x + 2 * log (log x) := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
          log_pow]
        push_cast
        ring
    rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
    linarith

/-- For `p ≥ 1` and `x ≥ 1`, `log x / x ^ p ≤ 1 / e`, since `log x ≤ x / e` and `x ≤ x ^ p`. -/
theorem log_div_rpow_le_exp_neg_one {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) :
    log x / x ^ p ≤ exp (-1) := by
  have hx0 : 0 < x := by linarith
  have h_log : log x / x ≤ exp (-1) := by
    simpa [exp_neg, exp_log hx0, div_eq_mul_inv] using mul_exp_neg_le_exp_neg_one (log x)
  calc log x / x ^ p
  _ ≤ log x / x := div_le_div_of_nonneg_left (log_nonneg hx) hx0
    (by simpa using rpow_le_rpow_of_exponent_le hx hp)
  _ ≤ exp (-1) := h_log

/-- `log y ≤ y ^ γ / (e γ)` for `y ≥ 0` and `γ > 0`: Mathlib's `Real.log_le_rpow_div` sharpened by
the factor `e`.

Adapted from the formalization in the paper project RemyDegenne/Essakine2026Tight (same author),
file `ForLMLExplore/Analysis/SpecialFunctions/Pow/Real.lean`. -/
theorem log_le_rpow_div_exp_one_mul {y γ : ℝ} (hy : 0 ≤ y) (hγ : 0 < γ) :
    log y ≤ y ^ γ / (exp 1 * γ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [log_zero, zero_rpow hγ.ne', zero_div]
  have hz : 0 < y ^ γ := rpow_pos_of_pos hy γ
  -- `log (y ^ γ / e) ≤ y ^ γ / e - 1`, and `log (y ^ γ / e) = γ log y - 1`
  have h := log_le_sub_one_of_pos (show 0 < y ^ γ / exp 1 by positivity)
  rw [log_div hz.ne' (exp_pos 1).ne', log_exp, log_rpow hy, sub_le_sub_iff_right] at h
  rw [le_div_iff₀ (exp_pos 1)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- If `1 ≤ y ≤ M (log y)²`, then `log y ≤ (8 / 5) log (4 M)`.

Adapted from the formalization in the paper project RemyDegenne/Essakine2026Tight (same author),
file `ForLMLExplore/Analysis/SpecialFunctions/Pow/Real.lean`, where `M > 0` is assumed. -/
theorem log_le_of_le_mul_sq_log {y M : ℝ} (hy : 1 ≤ y) (h : y ≤ M * log y ^ 2) :
    log y ≤ 8 / 5 * log (4 * M) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 ≤ log y := log_nonneg hy
  have hM : 0 < M := by
    by_contra! hM
    nlinarith [mul_nonneg (neg_nonneg.2 hM) (sq_nonneg (log y))]
  have he : 2.7 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  -- `log y ≤ 16 / (3 e) y ^ (3 / 16)`, hence `log² y ≤ 4 y ^ (3 / 8)`
  have h1 : log y ≤ 16 / (3 * exp 1) * y ^ (3 / 16 : ℝ) := by
    calc log y ≤ y ^ (3 / 16 : ℝ) / (exp 1 * (3 / 16)) :=
          log_le_rpow_div_exp_one_mul hy0.le (by norm_num)
      _ = 16 / (3 * exp 1) * y ^ (3 / 16 : ℝ) := by field_simp
  have h2 : log y ^ 2 ≤ 4 * y ^ (3 / 8 : ℝ) := by
    calc log y ^ 2 ≤ (16 / (3 * exp 1) * y ^ (3 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog h1 2
      _ = (16 / (3 * exp 1)) ^ 2 * y ^ (3 / 8 : ℝ) := by
          rw [mul_pow, sq (y ^ (3 / 16 : ℝ)), ← rpow_add hy0]; norm_num
      _ ≤ 4 * y ^ (3 / 8 : ℝ) := by
          gcongr
          rw [div_pow, div_le_iff₀ (by positivity)]
          nlinarith
  -- so `y = y ^ (5 / 8) y ^ (3 / 8) ≤ 4 M y ^ (3 / 8)`, that is `y ^ (5 / 8) ≤ 4 M`
  have h3 : y ^ (5 / 8 : ℝ) ≤ 4 * M := by
    have hy38 : 0 < y ^ (3 / 8 : ℝ) := rpow_pos_of_pos hy0 _
    refine le_of_mul_le_mul_right ?_ hy38
    rw [← rpow_add hy0, show (5 / 8 : ℝ) + 3 / 8 = 1 by norm_num, rpow_one]
    calc y ≤ M * log y ^ 2 := h
      _ ≤ M * (4 * y ^ (3 / 8 : ℝ)) := by gcongr
      _ = 4 * M * y ^ (3 / 8 : ℝ) := by ring
  have h5 : 5 / 8 * log y ≤ log (4 * M) := by
    rw [← log_rpow hy0]
    exact log_le_log (rpow_pos_of_pos hy0 _) h3
  linarith

/-- If `g n / log n → D` as `n → ∞` and `D < c`, then eventually `g n < c log n`. -/
theorem eventually_lt_mul_log_of_tendsto_div_log {g : ℕ → ℝ} {D c : ℝ}
    (hg : Tendsto (fun n : ℕ ↦ g n / log n) atTop (𝓝 D)) (hc : D < c) :
    ∀ᶠ n : ℕ in atTop, g n < c * log n := by
  filter_upwards [hg.eventually_lt_const hc,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with n hn hlog
  exact (div_lt_iff₀ hlog).mp hn

/-- For `r < c` and every constant `C`, eventually `r log (n + 1) + C ≤ c log n`. -/
theorem eventually_mul_log_add_one_add_le_mul_log {r c : ℝ} (hrc : r < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, r * log (n + 1) + C ≤ c * log n := by
  filter_upwards [((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (sub_pos.2 hrc)).eventually_ge_atTop (|r| * log 2 + C), eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_apply] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- `log n ≤ log (n + 1) ≤ log n + log 2`
  have hlog : log n ≤ log (n + 1) := log_le_log (by positivity) (by linarith)
  have hlog2 : log (n + 1) ≤ log n + log 2 := by
    rw [← log_mul (by positivity) two_ne_zero]
    exact log_le_log (by positivity) (by linarith)
  rcases le_or_gt 0 r with hr | hr
  · nlinarith [abs_of_nonneg hr]
  · nlinarith [abs_of_neg hr, log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]

/-- If `L n / log n → 1` as `n → ∞`, then `(L n / D + K) / log n → 1 / D`. Bounds of this shape
on the expected number of pulls of an arm come from the analysis of KL-UCB [LS, Theorem 10.6] at
an exploration level `L n`, for example `log (1 + n log² n)`. -/
theorem tendsto_div_add_div_log {L : ℕ → ℝ} (hL : Tendsto (fun n : ℕ ↦ L n / log n) atTop (𝓝 1))
    (D K : ℝ) : Tendsto (fun n : ℕ ↦ (L n / D + K) / log n) atTop (𝓝 D⁻¹) := by
  have h_log : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have := (hL.mul_const D⁻¹).add ((tendsto_inv_atTop_zero.comp h_log).const_mul K)
  simp only [one_mul, mul_zero, add_zero] at this
  refine this.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- If `L n / log n → 1` as `n → ∞`, then `(K + D (L n + √(b L n) + 1)) / log n → D` for every
`b ≥ 0`. Bounds of this shape on the expected number of pulls of an arm come from [LS, Lemma 8.2]
(with `b = π`) at an exploration level `L n`, for example `log n` or `log (1 + n log² n)`. -/
theorem tendsto_add_mul_add_sqrt_add_one_div_log {L : ℕ → ℝ}
    (hL : Tendsto (fun n : ℕ ↦ L n / log n) atTop (𝓝 1)) (K D : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ ↦ (K + D * (L n + √(b * L n) + 1)) / log n) atTop (𝓝 D) := by
  have h_log : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_inv : Tendsto (fun n : ℕ ↦ (log n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h_log
  -- `√(L n) / log n = √(L n / log n · (log n)⁻¹)` tends to `√(1 · 0) = 0`
  have h_sqrt : Tendsto (fun n : ℕ ↦ √(L n) / log n) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ √(L n / log n * (log n)⁻¹)) atTop (𝓝 0) := by
      simpa using (hL.mul h_inv).sqrt
    refine this.congr' ?_
    filter_upwards [h_log.eventually_gt_atTop 0] with n hn
    field_simp
    simp [sqrt_div', hn.le, mul_div_cancel₀ _ hn.ne']
  have := ((h_inv.const_mul (K + D)).add (hL.const_mul D)).add (h_sqrt.const_mul (D * √b))
  simp only [mul_zero, mul_one, zero_add, add_zero] at this
  refine this.congr fun n ↦ ?_
  rw [sqrt_mul hb]
  ring

/-- Let `0 < Δ`, `b ≥ 0`, `L n / log n → 1` and `C / Δ² < c`. If for every `ε ∈ (0, Δ)` some
constant `K` gives `x n ≤ K + C / (Δ - ε)² (L n + √(b L n) + 1)` for all `n`, then eventually
`x n ≤ c log n`; that is, `limsup_n x n / log n ≤ C / Δ²`. This turns finite-time bounds of the
shape of [LS, Lemma 8.2] on the expected number of pulls of an arm with gap `Δ` into asymptotic
ones. -/
theorem eventually_le_mul_log_of_forall_le_add_mul_add_sqrt_add_one {x L : ℕ → ℝ} {Δ C b c : ℝ}
    (hΔ : 0 < Δ) (hL : Tendsto (fun n : ℕ ↦ L n / log n) atTop (𝓝 1)) (hb : 0 ≤ b)
    (hx : ∀ ε ∈ Set.Ioo 0 Δ, ∃ K, ∀ n, x n ≤ K + C / (Δ - ε) ^ 2 * (L n + √(b * L n) + 1))
    (hc : C / Δ ^ 2 < c) :
    ∀ᶠ n : ℕ in atTop, x n ≤ c * log n := by
  -- choose `ε ∈ (0, Δ)` with `C / (Δ - ε)² < c`, by continuity at `ε = 0`
  have h_cont : ContinuousAt (fun ε : ℝ ↦ C / (Δ - ε) ^ 2) 0 :=
    continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
      (by simpa using hΔ.ne')
  obtain ⟨ε, hεc, hε⟩ := ((h_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (by simpa using hc)).and (Ioo_mem_nhdsGT hΔ) |>.exists
  obtain ⟨K, hK⟩ := hx ε hε
  filter_upwards [eventually_lt_mul_log_of_tendsto_div_log
    (tendsto_add_mul_add_sqrt_add_one_div_log hL K _ hb) hεc] with n hn
  exact (hK n).trans hn.le

/-- If `f n / log n → ∞` as `n → ∞`, then the natural ceilings `⌈f n - c⌉₊` also grow faster than
`log n`, which turns a real lower bound `f n - c` on a natural quantity into a natural one. -/
theorem tendsto_natCeil_sub_div_log {f : ℕ → ℝ} (c : ℝ)
    (hf : Tendsto (fun n : ℕ ↦ f n / log n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (⌈f n - c⌉₊ : ℝ) / log n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ -c / log n) atTop (𝓝 0) := hlog.const_div_atTop _
  refine tendsto_atTop_mono' _ ?_ (hf.atTop_add hc)
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  rw [← add_div, ← sub_eq_add_neg]
  exact div_le_div_of_nonneg_right (Nat.le_ceil _) hn.le

/-- **Inverting `x ↦ x - a log x`.** For `a > 0` and `x > 0`, `a log x + b < x` as soon as
`x ≥ 2 a log (2 a) + 2 b`. This turns a sample size condition of the form `a log n + b < n`, which
defines `n` only implicitly, into an explicit lower bound on `n`. -/
theorem mul_log_add_lt {a b x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : 2 * a * log (2 * a) + 2 * b ≤ x) : a * log x + b < x := by
  -- `log x = log (2 a) + log (x / (2 a)) ≤ log (2 a) + x / (2 a) - 1`.
  have hlog : log x ≤ log (2 * a) + x / (2 * a) - 1 := by
    have h_div := log_le_sub_one_of_pos (div_pos hx (mul_pos two_pos ha))
    rw [log_div hx.ne' (by positivity)] at h_div
    linarith
  have h_mul : a * log x ≤ a * log (2 * a) + x / 2 - a := by
    have := mul_le_mul_of_nonneg_left hlog ha.le
    rw [show a * (log (2 * a) + x / (2 * a) - 1) = a * log (2 * a) + x / 2 - a by
      field_simp] at this
    exact this
  linarith

/-- A multiple of `log (1 + x)` is negligible with respect to any linear function: for every real
`a` and every `ε > 0`, some constant `K` satisfies `a log (1 + x) ≤ ε x + K` for all `x ≥ 0`. -/
theorem exists_forall_mul_log_one_add_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ x, 0 ≤ x → a * log (1 + x) ≤ ε * x + K := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨0, fun x hx ↦ ?_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg ha (log_nonneg (by linarith : 1 ≤ 1 + x)),
      mul_nonneg hε.le hx]
  refine ⟨ε + a * log (2 * (a / ε)), fun x hx ↦ ?_⟩
  have h := mul_log_add_lt (a := a / ε) (b := -(a / ε * log (2 * (a / ε)))) (x := 1 + x)
    (div_pos ha hε) (by linarith) (by linarith)
  calc a * log (1 + x)
  _ = ε * (a / ε * log (1 + x) + -(a / ε * log (2 * (a / ε)))) + a * log (2 * (a / ε)) := by
    field_simp
    ring
  _ ≤ ε * (1 + x) + a * log (2 * (a / ε)) := by gcongr
  _ = ε * x + (ε + a * log (2 * (a / ε))) := by ring

/-- For `δ ∈ (0, 1]`, `log (x / δ) ≤ log (1 / δ) + log x`, with equality for `x ≠ 0`. The
thresholds `log (r n / δ)` of fixed-confidence identification are thus at most
`log (1 / δ) + log (r n)`. -/
theorem log_div_le_log_one_div_add_log (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    log (x / δ) ≤ log (1 / δ) + log x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_div, log_zero, add_zero]
    exact log_nonneg (one_le_one_div hδ hδ1)
  · rw [log_div hx hδ.ne', one_div, log_inv]
    linarith

/-- If `0 < a ≤ M b` with `M > 0`, then `log a - log b ≤ log M`. -/
theorem log_sub_log_le_log_of_le_mul {a b M : ℝ} (ha : 0 < a) (hM : 0 < M) (h : a ≤ M * b) :
    log a - log b ≤ log M := by
  have hb : 0 < b := pos_of_mul_pos_right (ha.trans_le h) hM.le
  have := log_le_log ha h
  rw [log_mul hM.ne' hb.ne'] at this
  linarith

/-- For `0 ≤ γ < 1`, `⌈log (1 - γ)⁻¹⌉₊ + 1 ≤ 2 log (e / (1 - γ))`. The left-hand side counts the
levels `0, …, ⌈log (1 - γ)⁻¹⌉₊` of a recursion run for `log (1 - γ)⁻¹` steps, as in the union
bounds of model-based policy evaluation with a generative model. -/
theorem natCeil_log_inv_one_sub_add_one_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1) :
    (⌈log (1 - γ)⁻¹⌉₊ : ℝ) + 1 ≤ 2 * log (exp 1 / (1 - γ)) := by
  have hu : 0 < 1 - γ := sub_pos.2 hγ
  have hy : 0 ≤ log (1 - γ)⁻¹ := log_nonneg ((one_le_inv₀ hu).2 (by linarith))
  have h := Nat.ceil_lt_add_one hy
  rw [log_div (exp_pos 1).ne' hu.ne', log_exp]
  rw [log_inv] at h hy ⊢
  linarith

/-- For `δ > 1` and `y > 1`, `⌊log y / log (δ / (δ - 1))⌋₊ + 1 ≤ ⌈δ log y⌉₊`. The left-hand side
counts the slices `c ^ k ≤ N < c ^ (k + 1)` of ratio `c = δ / (δ - 1)` that meet `[1, y]`, as in
the peeling bounds of self-normalized deviations. -/
theorem natFloor_log_div_log_div_sub_one_add_one_le_natCeil_mul_log {δ y : ℝ} (hδ : 1 < δ)
    (hy : 1 < y) : ⌊log y / log (δ / (δ - 1))⌋₊ + 1 ≤ ⌈δ * log y⌉₊ := by
  have hδ0 : 0 < δ := one_pos.trans hδ
  have hδ1 : 0 < δ - 1 := sub_pos.2 hδ
  -- `log (δ / (δ - 1)) = -log (1 - 1 / δ) > 1 / δ`
  have h_logc : 1 / δ < log (δ / (δ - 1)) := by
    have h_ne : (δ - 1) / δ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hδ0.ne']
      linarith
    have h := log_lt_sub_one_of_pos (div_pos hδ1 hδ0) h_ne
    have h_eq : (δ - 1) / δ - 1 = -(1 / δ) := by field_simp; ring
    rw [show δ / (δ - 1) = ((δ - 1) / δ)⁻¹ from (inv_div _ _).symm, log_inv]
    linarith
  have h_logc0 : 0 < log (δ / (δ - 1)) := (one_div_pos.2 hδ0).trans h_logc
  have h_logy : 0 < log y := log_pos hy
  -- `log y / log c < δ log y`
  have h_lt : log y / log (δ / (δ - 1)) < δ * log y := by
    rw [div_lt_iff₀ h_logc0]
    have h1 : 1 < δ * log (δ / (δ - 1)) := by
      calc (1 : ℝ) = δ * (1 / δ) := by field_simp
      _ < δ * log (δ / (δ - 1)) := mul_lt_mul_of_pos_left h_logc hδ0
    nlinarith
  have h_floor := Nat.floor_le (div_nonneg h_logy.le h_logc0.le)
  have h_ceil := Nat.le_ceil (δ * log y)
  have h_cast : (⌊log y / log (δ / (δ - 1))⌋₊ : ℝ) < ⌈δ * log y⌉₊ := by linarith
  exact Nat.cast_lt.1 h_cast

/-- For `c > 1` and `1 ≤ x ≤ y`, there is `k < ⌊log y / log c⌋₊ + 1` with
`c ^ k ≤ x < c ^ (k + 1)`: `⌊log y / log c⌋₊ + 1` slices of ratio `c` cover `[1, y]`. This is
Mathlib's `exists_nat_pow_near` with a bound on the exponent. -/
theorem exists_lt_natFloor_log_div_log_add_one_pow_near {c x y : ℝ} (hc : 1 < c) (hx : 1 ≤ x)
    (hxy : x ≤ y) : ∃ k < ⌊log y / log c⌋₊ + 1, c ^ k ≤ x ∧ x < c ^ (k + 1) := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hx hc
  refine ⟨k, Nat.lt_succ_of_le (Nat.le_floor ?_), hk, hk'⟩
  -- the slices meeting `[1, y]` are those with `c ^ k ≤ y`
  rw [le_div_iff₀ (log_pos hc), ← log_pow]
  exact log_le_log (pow_pos (one_pos.trans hc) k) (hk.trans hxy)

/-- For `c, n, δ > 0` with `c n ≤ x`, `c exp (-log (x / δ)) ≤ δ / n`: if each of `n` bad events
has probability at most `c exp (-L)` at the confidence level `L = log (x / δ)`, their union has
probability at most `δ`. -/
theorem mul_exp_neg_log_div_le {c x n δ : ℝ} (hc : 0 < c) (hn : 0 < n) (hδ : 0 < δ)
    (h : c * n ≤ x) : c * exp (-log (x / δ)) ≤ δ / n := by
  have hx : 0 < x := (mul_pos hc hn).trans_le h
  rw [exp_neg, exp_log (div_pos hx hδ), inv_div, ← mul_div_assoc, div_le_div_iff₀ hx hn]
  nlinarith

/-- For `c ≥ 0` and `δ > 0`, `c exp (-log (c / δ)) ≤ δ`, including for `c = 0`: if each of `c` bad
events has probability at most `exp (-L)` at the confidence level `L = log (c / δ)`, their union
has probability at most `δ`. -/
theorem mul_exp_neg_log_div_le_of_nonneg {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    c * exp (-log (c / δ)) ≤ δ := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hδ.le
  simpa using mul_exp_neg_log_div_le hc one_pos hδ (mul_one c).le

/-- If `r n = O(n ^ p)`, then `log (r n) ≤ ε n` for all large `n`, for every `ε > 0`. -/
theorem eventually_log_le_mul_of_isBigO {r : ℕ → ℝ} {p : ℝ}
    (hr : r =O[atTop] fun n ↦ (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, log (r n) ≤ ε * n := by
  -- `log (r n) ≤ log C + p log n = o(n)`.
  obtain ⟨C, hC, hrC⟩ := hr.exists_pos
  have hg : (fun n : ℕ ↦ log C + p * log n) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
    ((Asymptotics.isLittleO_const_id_atTop (log C)).add
      (isLittleO_log_id_atTop.const_mul_left p)).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hrC.bound, hg.bound hε, eventually_gt_atTop 0] with n hrn hgn hn
  rcases eq_or_ne (r n) 0 with h | h
  · simp only [h, log_zero]
    positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg hn'.le p)] at hrn
  rw [Real.norm_of_nonneg hn'.le] at hgn
  calc log (r n)
  _ = log |r n| := (log_abs _).symm
  _ ≤ log (C * n ^ p) := log_le_log (abs_pos.2 h) hrn
  _ = log C + p * log n := by rw [log_mul hC.ne' (rpow_pos_of_pos hn' p).ne', log_rpow hn']
  _ ≤ ε * n := (le_abs_self _).trans hgn

/-- `log (1 / x) → ∞` as `x → 0⁺`. -/
theorem tendsto_log_one_div_nhdsGT_zero : Tendsto (fun x ↦ log (1 / x)) (𝓝[>] 0) atTop := by
  simpa using tendsto_log_one_div_sub_atTop 0

/-- If `u n / n` converges, for a nonnegative sequence `u`, then `log (u n + 1) / n` tends to `0`:
the logarithm of a sequence of at most linear growth is negligible. -/
theorem tendsto_log_add_one_div_natCast {u : ℕ → ℝ} {x : ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ log (u n + 1) / n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ log (x + 2) / n + log n / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have hx : 0 < x + 2 := by
    linarith [ge_of_tendsto' hu fun n ↦ div_nonneg (hu0 n) n.cast_nonneg]
  refine squeeze_zero' (.of_forall fun n ↦
    div_nonneg (log_nonneg (by linarith [hu0 n])) n.cast_nonneg) ?_ hup
  filter_upwards [hu.eventually_le_const (lt_add_one x), eventually_ge_atTop 1] with n hn h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity)] at hn
  rw [← add_div, ← log_mul hx.ne' (by positivity)]
  have := hu0 n
  gcongr
  linarith

/-- `log (n + 1) / n → 0` as `n → ∞`. -/
theorem tendsto_log_natCast_add_one_div_natCast :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 1) / n) atTop (𝓝 0) :=
  tendsto_log_add_one_div_natCast (x := 1) (fun n ↦ n.cast_nonneg) <| by
    simpa using tendsto_natCast_div_add_atTop (0 : ℝ)

/-- `log (n (n + 1)) / n → 0` as `n → ∞`. -/
theorem tendsto_log_natCast_mul_add_one_div_natCast :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) * (n + 1)) / n) atTop (𝓝 0) := by
  -- `log (n (n + 1)) / n = log n / n + log (n + 1) / n` for `n ≠ 0`
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).add tendsto_log_natCast_add_one_div_natCast
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [log_mul (Nat.cast_ne_zero.2 hn) (Nat.cast_add_one_ne_zero n), add_div]

/-- The logarithm of `⌊log n⌋₊` is negligible with respect to `log n`: `log ⌊log n⌋₊ / log n → 0`
as `n → ∞`. -/
theorem tendsto_log_natFloor_log_div_log :
    Tendsto (fun n : ℕ ↦ log ⌊log n⌋₊ / log n) atTop (𝓝 0) := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (log_natCast_nonneg _)
    (log_natCast_nonneg n)) ?_ h
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 := one_le_log_natCast_of_three_le hn
  have hpos : (0 : ℝ) < ⌊log n⌋₊ := Nat.cast_pos.2 (Nat.floor_pos.2 h1)
  simp only [Function.comp_apply, id_eq]
  gcongr
  exact Nat.floor_le (by linarith)

/-- **The crossing time of the thresholds `(1 + ε) log (1 / δ) + ε T` by a statistic growing like
`κ T`** (the counting step of the asymptotic sample complexity of the GLRT,
[GK16, proof of Theorem 14]). Let `1 < κ c`. There is an `ε > 0` such that, for every round `T₀`
and every finite `S`, for all small enough `δ`, there is a round `N ≥ T₀` with
`N + S ≤ c log (1 / δ)` such that `ε log (1 / δ) ≤ T` and `(1 + ε) log (1 / δ) + ε T < κ T` for
every `T ≥ N`. -/
lemma exists_eventually_exists_add_le_mul_and_forall_ofReal_lt_mul {κ c : ℝ≥0}
    (hκc : 1 < κ * c) :
    ∃ ε > 0, ∀ (T₀ : ℕ) {S : ℝ≥0∞}, S ≠ ∞ →
      ∀ᶠ δ in 𝓝[>] 0, ∃ N ≥ T₀, N + S ≤ c * ENNReal.ofReal (log (1 / δ)) ∧ ∀ T : ℕ, N ≤ T →
        ε * log (1 / δ) ≤ T ∧ ENNReal.ofReal ((1 + ε) * log (1 / δ) + ε * T) < κ * T := by
  have hκc' : 1 < (κ : ℝ) * c := mod_cast hκc
  have hc : 0 < (c : ℝ) := pos_of_mul_pos_right (one_pos.trans hκc') κ.coe_nonneg
  -- Choose `η` with `1 / c < η < κ`, and `ε` with `(1 + ε) η + ε < κ`: if `log (1 / δ) ≤ η T`,
  -- the threshold is below `κ T`.
  obtain ⟨η, hcη, hηκ⟩ : ∃ η, (c : ℝ)⁻¹ < η ∧ η < κ :=
    exists_between ((inv_lt_iff_one_lt_mul₀' hc).2 (by linarith))
  have hη : 0 < η := (inv_pos.2 hc).trans hcη
  have hκ : 0 < (κ : ℝ) := hη.trans hηκ
  have hηc : 0 < (c : ℝ) - η⁻¹ := sub_pos.2 (inv_lt_of_inv_lt₀ hc hcη)
  obtain ⟨ε, hε, hε_lt⟩ := exists_between
    (lt_min (div_pos (sub_pos.2 hηκ) (by positivity : 0 < 1 + η)) (inv_pos.2 hη))
  obtain ⟨hεκ, hεη⟩ := lt_min_iff.1 hε_lt
  rw [lt_div_iff₀ (by positivity)] at hεκ
  have hεη' : ε * η ≤ 1 := by simpa [hη.ne'] using mul_le_mul_of_nonneg_right hεη.le hη.le
  refine ⟨ε, hε, fun T₀ S hS ↦ ?_⟩
  set M := max T₀ 1
  have hL := tendsto_log_one_div_nhdsGT_zero
  filter_upwards [hL.eventually_ge_atTop ((M + 1 + S.toReal) / (c - η⁻¹)),
    hL.eventually_ge_atTop 0] with δ hLδ hL0
  set L := log (1 / δ)
  -- From `N = max M ⌈L / η⌉` rounds on, `L ≤ η T`.
  set N := max M ⌈L / η⌉₊
  refine ⟨N, by omega, ?_, fun T hT ↦ ?_⟩
  · -- `N + S ≤ M + L / η + 1 + S ≤ c L`.
    have hceil : (⌈L / η⌉₊ : ℝ) ≤ L / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hN : (N : ℝ) ≤ M + (L / η + 1) := by
      rw [Nat.cast_max]
      have hM : (0 : ℝ) ≤ M := M.cast_nonneg
      exact max_le (by linarith [div_nonneg hL0 hη.le]) (by linarith)
    rw [div_le_iff₀ hηc] at hLδ
    have h_div : L / η = η⁻¹ * L := by ring
    calc (N : ℝ≥0∞) + S
    _ = ENNReal.ofReal (N + S.toReal) := by
      rw [ENNReal.ofReal_add N.cast_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hS]
    _ ≤ ENNReal.ofReal (c * L) := ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = c * ENNReal.ofReal L := by rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · have hT1 : (1 : ℝ) ≤ T := mod_cast (show 1 ≤ T by omega)
    have hLT : L ≤ η * T := by
      rw [← div_le_iff₀' hη]
      exact (Nat.le_ceil _).trans (mod_cast (le_max_right _ _).trans hT)
    refine ⟨?_, ?_⟩
    · calc ε * L ≤ ε * (η * T) := by gcongr
      _ = ε * η * T := by ring
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul _
    · calc ENNReal.ofReal ((1 + ε) * L + ε * T)
      _ < ENNReal.ofReal (κ * T) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hκ (by linarith))).2 ?_
        have h1 : (1 + ε) * L ≤ (1 + ε) * (η * T) := by gcongr
        nlinarith
      _ = κ * T := by
        rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

/-- **The crossing time of the thresholds `log (1 / δ) + f T` by a statistic growing like `κ T`**.
Let `1 < κ c`, and let `f T ≤ ε T` eventually for every `ε > 0`. For every round `T₀` and every
finite `S`, for all small enough `δ`, there is a round `N ≥ T₀` with `N + S ≤ c log (1 / δ)`
such that `log (1 / δ) + f T < κ T` for every `T ≥ N`. -/
lemma eventually_exists_add_le_mul_and_forall_ofReal_add_lt_mul {κ c : ℝ≥0} (hκc : 1 < κ * c)
    {f : ℕ → ℝ} (hf : ∀ ε > 0, ∀ᶠ T in atTop, f T ≤ ε * T) (T₀ : ℕ) {S : ℝ≥0∞} (hS : S ≠ ∞) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ N ≥ T₀, N + S ≤ c * ENNReal.ofReal (log (1 / δ)) ∧
      ∀ T ≥ N, ENNReal.ofReal (log (1 / δ) + f T) < κ * T := by
  obtain ⟨ε, hε, h⟩ := exists_eventually_exists_add_le_mul_and_forall_ofReal_lt_mul hκc
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hf ε hε)
  filter_upwards [h (max T₀ T₁) hS, tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop 0]
    with δ ⟨N, hN, hNc, hNlt⟩ hδ
  refine ⟨N, le_of_max_le_left hN, hNc, fun T hT ↦ (ENNReal.ofReal_le_ofReal ?_).trans_lt
    (hNlt T hT).2⟩
  nlinarith [hT₁ T ((le_of_max_le_right hN).trans hT)]

/-- **The crossing time of the thresholds `log (1 / δ) + K` by a statistic growing like `κ T`**: for
`1 < κ c`, a round `T₀` and a finite `S`, for all small enough `δ > 0` there is a round `N ≥ T₀`
with `N + S ≤ c log (1 / δ)` from which on `log (1 / δ) + K ≤ κ T`. -/
lemma eventually_exists_add_le_mul_and_forall_add_le_mul {κ c : ℝ≥0} (hκc : 1 < κ * c) (K : ℝ)
    (T₀ : ℕ) {S : ℝ≥0∞} (hS : S ≠ ∞) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ N ≥ T₀, N + S ≤ c * ENNReal.ofReal (log (1 / δ)) ∧
      ∀ T : ℕ, N ≤ T → log (1 / δ) + K ≤ κ * T := by
  filter_upwards [eventually_exists_add_le_mul_and_forall_ofReal_add_lt_mul hκc (f := fun _ ↦ K)
    (fun ε hε ↦ (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop K) T₀ hS]
    with δ ⟨N, hN, hNc, hNlt⟩
  refine ⟨N, hN, hNc, fun T hT ↦ (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  exact (hNlt T hT).le

/-- `log (1 + y / x) = log (x + y) - log x` for `x ≠ 0` and `x + y ≠ 0`. -/
theorem log_one_add_div {x y : ℝ} (hx : x ≠ 0) (hxy : x + y ≠ 0) :
    log (1 + y / x) = log (x + y) - log x := by
  rw [← log_div hxy hx, one_add_div hx]

/-- `log (1 + z ^ 2) ≤ 2 log (z + 1)` for `z ≥ 0`, since `1 + z ^ 2 ≤ (z + 1) ^ 2`. -/
theorem log_one_add_sq_le_two_mul_log_add_one {z : ℝ} (hz : 0 ≤ z) :
    log (1 + z ^ 2) ≤ 2 * log (z + 1) := by
  calc log (1 + z ^ 2) ≤ log ((z + 1) ^ 2) := log_le_log (by positivity) (by nlinarith)
    _ = 2 * log (z + 1) := by rw [log_pow, Nat.cast_ofNat]

/-- `log m + 1 ≤ 2 log (1 + m)` for every `m > 0`. -/
theorem log_add_one_le_two_mul_log_one_add {m : ℝ} (hm : 0 < m) :
    log m + 1 ≤ 2 * log (1 + m) := by
  -- `4 m ≤ (1 + m) ^ 2` and `log 4 ≥ 1`
  have h : log (2 ^ 2 * m) ≤ log ((1 + m) ^ 2) :=
    log_le_log (by positivity) (by nlinarith [sq_nonneg (1 - m)])
  rw [log_mul (by positivity) hm.ne', log_pow, log_pow] at h
  push_cast at h
  linarith [log_two_gt_d9]

/-- `1 ≤ (x + 1 / 2) log (1 + x⁻¹)` for `x > 0`: the first term of the series of
`log (1 + 1 / x)` in powers of `1 / (2 x + 1)` (`Real.hasSum_log_one_add_inv`). -/
theorem one_le_add_half_mul_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    1 ≤ (x + 1 / 2) * log (1 + x⁻¹) := by
  have h0 := le_hasSum (hasSum_log_one_add_inv hx) 0 (fun j _ ↦ by positivity)
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at h0
  have hpos : 0 < 2 * x + 1 := by linarith
  calc (1 : ℝ) = (x + 1 / 2) * (2 * (1 / (2 * x + 1))) := by field_simp
    _ ≤ _ := by gcongr

/-- `(1 + t) log (1 + t) - t - t log (1 + t / 2) ≤ 0` for `t ≥ 0`: the function vanishes at `0`
and its derivative `log ((1 + t) / (1 + t / 2)) - t / (2 + t)` is nonpositive. -/
theorem one_add_mul_log_one_add_sub_sub_mul_log_nonpos {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * log (1 + t) - t - t * log (1 + t / 2) ≤ 0 := by
  set f : ℝ → ℝ := fun t ↦ (1 + t) * log (1 + t) - t - t * log (1 + t / 2) with hf
  have hderiv : ∀ x, 0 ≤ x →
      HasDerivAt f (log (1 + x) - log (1 + x / 2) - x / (2 + x)) x := by
    intro x hx
    have h1 : (1 + x) ≠ 0 := by linarith
    have h2 : (1 + x / 2) ≠ 0 := by linarith
    have := ((((hasDerivAt_id' x).const_add 1).mul
      (((hasDerivAt_id' x).const_add 1).log h1)).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_id' x).mul ((((hasDerivAt_id' x).div_const 2).const_add 1).log h2))
    convert this using 1
    field_simp
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hderiv x hx'.le).deriv]
      have hx0 : 0 < 1 + x / 2 := by linarith
      have : log (1 + x) - log (1 + x / 2) ≤ x / (2 + x) := by
        rw [← log_div (by linarith) hx0.ne']
        refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
        ring
      linarith
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simpa [hf] using this

/-- **Bernstein's lower bound on Bennett's function**: for `u ≥ 0`,
`u ^ 2 / (2 (1 + u / 3)) ≤ (1 + u) log (1 + u) - u`. -/
theorem sq_div_two_mul_one_add_div_three_le_one_add_mul_log_one_add_sub {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ (1 + u) * log (1 + u) - u := by
  -- Fenchel–Young at `t = 3 u / (3 + u) < 3`: `(1 + u) (1 + t - log (1 + u)) ≤ exp t`, while
  -- `exp t ≤ 1 + t + t ^ 2 / (2 (1 - t / 3))` (Tau Ceti's `exp_le_one_add_add_sq_div_of_le`)
  set t := 3 * u / (3 + u) with ht_def
  have ht3 : t < 3 := by
    rw [ht_def, div_lt_iff₀ (by positivity)]
    linarith
  have h₁ : (1 + u) * (t - log (1 + u) + 1) ≤ exp t :=
    calc (1 + u) * (t - log (1 + u) + 1) ≤ (1 + u) * exp (t - log (1 + u)) := by
          gcongr
          exact add_one_le_exp _
      _ = exp t := by
          rw [exp_sub, exp_log (by linarith)]
          field_simp
  have h₂ := exp_le_one_add_add_sq_div_of_le le_rfl (by positivity) ht3
  have h₃ : t ^ 2 / (2 * (1 - t / 3)) = t * u - u ^ 2 / (2 * (1 + u / 3)) := by
    rw [ht_def]
    field_simp
    ring
  linarith

/-- `(y + 1) log (y + 1) - y log y - log (y + 1 / 2) ≤ 1` for every `y ≥ 0`. -/
theorem add_one_mul_log_sub_le_one {y : ℝ} (hy : 0 ≤ y) :
    (y + 1) * log (y + 1) - y * log y - log (y + 1 / 2) ≤ 1 := by
  rcases hy.eq_or_lt with rfl | hy
  · have : log (1 / 2 : ℝ) = - log 2 := by rw [one_div, log_inv]
    simp only [zero_add, one_mul, log_one, zero_mul, sub_zero, this]
    linarith [log_two_lt_d9]
  have h := one_add_mul_log_one_add_sub_sub_mul_log_nonpos (t := y⁻¹) (by positivity)
  have e1 : log (1 + y⁻¹) = log (y + 1) - log y := by
    rw [inv_eq_one_div, log_one_add_div hy.ne' (by positivity)]
  have e2 : log (1 + y⁻¹ / 2) = log (y + 1 / 2) - log y := by
    rw [← log_one_add_div hy.ne' (by positivity), div_div, mul_comm, ← div_div, one_div]
  rw [e1, e2] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  have : y * ((1 + y⁻¹) * (log (y + 1) - log y) - y⁻¹ - y⁻¹ * (log (y + 1 / 2) - log y)) =
      (y + 1) * log (y + 1) - y * log y - log (y + 1 / 2) - 1 := by
    field_simp
    ring
  rw [this] at h'
  linarith

/-- `m log m - (m - 1) log (m - 1) ≤ log m + 1` for every `m ≥ 1`, with `0 log 0 = 0`. -/
theorem mul_log_sub_mul_log_le_log_add_one {m : ℝ} (hm : 1 ≤ m) :
    m * log m - (m - 1) * log (m - 1) ≤ log m + 1 := by
  have h1 := add_one_mul_log_sub_le_one (y := m - 1) (by linarith)
  have h2 : log (m - 1 + 1 / 2) ≤ log m := log_le_log (by linarith) (by linarith)
  rw [sub_add_cancel] at h1
  linarith

/-- One step of the logarithmic sum bound: for `0 ≤ U`, `0 ≤ u` and `u ≤ max 1 U`,
`u / max 1 U ≤ 3 (log (U + u + 1) - log (U + 1))`. -/
private theorem div_max_one_le_three_mul_log_sub_log {U u : ℝ} (hU : 0 ≤ U) (hu : 0 ≤ u)
    (huU : u ≤ max 1 U) : u / max 1 U ≤ 3 * (log (U + u + 1) - log (U + 1)) := by
  have hM : 0 < max 1 U := lt_max_of_lt_left one_pos
  have hb : 0 < U + u + 1 := by linarith
  -- `u / (U + u + 1) = 1 - (U + 1) / (U + u + 1) ≤ log ((U + u + 1) / (U + 1))`
  have hlog : u / (U + u + 1) ≤ log (U + u + 1) - log (U + 1) := by
    have h := one_sub_inv_le_log_of_pos (x := (U + u + 1) / (U + 1)) (by positivity)
    rw [inv_div, log_div hb.ne' (by linarith)] at h
    calc u / (U + u + 1) = 1 - (U + 1) / (U + u + 1) := by field_simp; ring
      _ ≤ _ := h
  -- `U + u + 1 ≤ 3 max 1 U`, since `U`, `u` and `1` are at most `max 1 U`
  have h3 : U + u + 1 ≤ 3 * max 1 U := by linarith [le_max_left 1 U, le_max_right 1 U]
  calc u / max 1 U ≤ 3 * (u / (U + u + 1)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hM hb]
        nlinarith
    _ ≤ 3 * (log (U + u + 1) - log (U + 1)) := by gcongr

/-- **The logarithmic sum bound**: if `0 ≤ u k ≤ max 1 (U k)` for every `k < n`, where
`U k = ∑_{i < k} u i`, then `∑_{k < n} u k / max 1 (U k) ≤ 3 log (U n + 1)`.

This is [MDJKLV21, Lemma 9], restated as [EV26, Lemma 28], with the constant `3` in place of `4`
and the hypothesis `u k ≤ 1` weakened to `u k ≤ max 1 (U k)`; see
`Real.sum_div_max_one_le_four_mul_log` for the stated form. That the constant `3` holds is
erratum E19 of the formalization of [EV26] in `github.com/RemyDegenne/Essakine2026Tight`
(file `notes/paper-errata.md`). Adapted from that formalization (file
`Essakine2026Tight/ForLMLExplore/Analysis/SpecialFunctions/Log/Basic.lean`, commit `9c77165d`,
by Rémy Degenne, Apache 2.0), which assumes `u k ∈ [0, 1]`. -/
theorem sum_div_max_one_le_three_mul_log {u : ℕ → ℝ} {n : ℕ} (hu : ∀ k < n, 0 ≤ u k)
    (huU : ∀ k < n, u k ≤ max 1 (∑ i ∈ Finset.range k, u i)) :
    ∑ k ∈ Finset.range n, u k / max 1 (∑ i ∈ Finset.range k, u i) ≤
      3 * log (∑ k ∈ Finset.range n, u k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hU : 0 ≤ ∑ i ∈ Finset.range n, u i :=
      Finset.sum_nonneg fun i hi ↦ hu i (by simp at hi; omega)
    have hstep := div_max_one_le_three_mul_log_sub_log hU (hu n n.lt_succ_self)
      (huU n n.lt_succ_self)
    have ih' := ih (fun k hk ↦ hu k (by omega)) (fun k hk ↦ huU k (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- **The logarithmic sum bound** in the form of [MDJKLV21, Lemma 9]: if `u k ∈ [0, 1]` for every
`k < n`, where `U k = ∑_{i < k} u i`, then `∑_{k < n} u k / max 1 (U k) ≤ 4 log (U n + 1)`.

The source indexes the sequence from `1`: with `u_t = u (t - 1)` and `n = T + 1`, the bound reads
`∑_{t = 0}^T u_{t+1} / max 1 U_t ≤ 4 log (U_{T+1} + 1)` for `U_t = ∑_{l = 1}^t u_l`. The sharper
constant `3` and weaker hypotheses are `Real.sum_div_max_one_le_three_mul_log`. -/
theorem sum_div_max_one_le_four_mul_log {u : ℕ → ℝ} {n : ℕ} (hu : ∀ k < n, u k ∈ Set.Icc 0 1) :
    ∑ k ∈ Finset.range n, u k / max 1 (∑ i ∈ Finset.range k, u i) ≤
      4 * log (∑ k ∈ Finset.range n, u k + 1) := by
  have hlog : 0 ≤ log (∑ k ∈ Finset.range n, u k + 1) :=
    log_nonneg (by linarith [Finset.sum_nonneg fun k hk ↦ (hu k (Finset.mem_range.1 hk)).1])
  have h := sum_div_max_one_le_three_mul_log (fun k hk ↦ (hu k hk).1)
    fun k hk ↦ (hu k hk).2.trans (le_max_left _ _)
  linarith

/-- **Jensen's inequality for `log (· + 1)`**: for nonnegative `x i` over a finset `s`,
`∑_{i ∈ s} log (x i + 1) ≤ #s log ((∑_{i ∈ s} x i) / #s + 1)`, by the concavity of the
logarithm. It sums per-arm logarithmic bounds over the arms. -/
theorem sum_log_add_one_le_card_mul_log {ι : Type*} {s : Finset ι}
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, log (x i + 1) ≤ s.card * log ((∑ i ∈ s, x i) / s.card + 1) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  have hK : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
    (p := fun i ↦ x i + 1) (fun _ _ ↦ inv_nonneg.2 hK.le) (by simp [hK.ne'])
    fun i hi ↦ Set.mem_Ioi.2 (by linarith [hx i hi])
  have hmean : ∑ i ∈ s, (s.card : ℝ)⁻¹ • (x i + 1) = (∑ i ∈ s, x i) / s.card + 1 := by
    simp only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    field_simp
  have hlog : ∑ i ∈ s, (s.card : ℝ)⁻¹ • log (x i + 1) = (∑ i ∈ s, log (x i + 1)) / s.card := by
    simp only [smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
  rw [hmean, hlog, div_le_iff₀ hK] at h
  linarith

/-- `t - 1 - log t → ∞` as `t → ∞`, since `log t ≤ t / e ≤ t / 2` for `t ≥ 0`
(`log_le_rpow_div_exp_one_mul`). -/
theorem tendsto_sub_one_sub_log_atTop : Tendsto (fun t ↦ t - 1 - log t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right _ (-1) (tendsto_id.atTop_div_const two_pos))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := log_le_rpow_div_exp_one_mul ht one_pos
  rw [rpow_one, mul_one] at h
  have he : t / exp 1 ≤ t / 2 := div_le_div_of_nonneg_left ht two_pos exp_one_gt_two.le
  simp only [id]
  linarith

/-- `t - 1 - log t → ∞` as `t → 0⁺`, since `-log t → ∞`. -/
theorem tendsto_sub_one_sub_log_nhdsGT_zero :
    Tendsto (fun t ↦ t - 1 - log t) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1) (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply]
  linarith

/-- Damping by a factor `δ ∈ [0, 1]` decreases `log (1 + t)`, for `t ≥ 0`, and keeps it
nonnegative. -/
theorem abs_log_one_add_mul_le {δ t : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    |log (1 + δ * t)| ≤ log (1 + t) := by
  have h0 : 0 ≤ δ * t := mul_nonneg hδ ht
  rw [abs_of_nonneg (log_nonneg (by linarith))]
  exact log_le_log (by linarith) (by nlinarith)

/-- `y ↦ log (1 + c y)` has derivative `c / (1 + c y)` wherever `1 + c y ≠ 0`. -/
theorem hasDerivAt_log_one_add_mul {c y : ℝ} (h : 1 + c * y ≠ 0) :
    HasDerivAt (fun y ↦ log (1 + c * y)) (c / (1 + c * y)) y := by
  simpa using (((hasDerivAt_id' y).const_mul c).const_add 1).log h

/-- `y ↦ log (1 - c y)` has derivative `-c / (1 - c y)` wherever `1 - c y ≠ 0`. -/
theorem hasDerivAt_log_one_sub_mul {c y : ℝ} (h : 1 - c * y ≠ 0) :
    HasDerivAt (fun y ↦ log (1 - c * y)) (-c / (1 - c * y)) y := by
  simpa [neg_div] using (((hasDerivAt_id' y).const_mul c).const_sub 1).log h

/-- For `0 ≤ x` with `8 x² ≤ 1`, `log (1 + 2 x) - log (1 - 2 x) ≤ 4 x + 32 x³ / 3`. It bounds the
binary relative entropy near `1 / 2` (`LMLExplore.klBerReal_one_div_two_add_le`). -/
theorem log_one_add_two_mul_sub_log_one_sub_two_mul_le {x : ℝ} (hx : 8 * x ^ 2 ≤ 1)
    (hx0 : 0 ≤ x) : log (1 + 2 * x) - log (1 - 2 * x) ≤ 4 * x + 32 / 3 * x ^ 3 := by
  -- the difference vanishes at `0` and its derivative `4 + 32 y² - 4 / (1 - 4 y²)` is
  -- nonnegative on `[0, x]`
  have hd : ∀ y ∈ Set.Icc 0 x,
      HasDerivAt (fun y ↦ 4 * y + 32 / 3 * y ^ 3 - (log (1 + 2 * y) - log (1 - 2 * y)))
        (4 + 32 * y ^ 2 - (2 / (1 + 2 * y) + 2 / (1 - 2 * y))) y := fun y hy ↦ by
    have h := (((hasDerivAt_id' y).const_mul 4).add (((hasDerivAt_pow 3 y).const_mul
      (32 / 3)))).sub ((hasDerivAt_log_one_add_mul (c := 2) (by linarith [hy.1])).sub
        (hasDerivAt_log_one_sub_mul (c := 2)
          (by nlinarith [hy.2] : (0 : ℝ) < 1 - 2 * y).ne'))
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := LMLExplore.apply_le_apply_of_hasDerivAt_of_nonneg_of_nonpos (x := 0) (x₀ := x)
    (fun y hy ↦ (hd y (by rwa [Set.uIcc_of_le hx0] at hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (Set.Ioo_subset_Icc_self
      (by rwa [min_eq_left hx0, max_eq_right hx0] at hy)))
    (fun y hy ↦ by
      have h1 : 0 < 1 + 2 * y := by linarith [hy.1]
      have h2 : 0 < 1 - 2 * y := by nlinarith [hy.2]
      have hy8 : 8 * y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      rw [div_add_div _ _ h1.ne' h2.ne', sub_nonneg, div_le_iff₀ (mul_pos h1 h2)]
      nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hy8)])
    (fun y hy ↦ absurd (hy.1.trans hy.2) hx0.not_gt)
  norm_num at h
  linarith

/-- `2 x ≤ log (1 + x) - log (1 - x)` for `0 ≤ x < 1`: the first term of the series
`log (1 + x) - log (1 - x) = 2 ∑ x ^ (2 k + 1) / (2 k + 1)` of nonnegative terms. -/
theorem two_mul_le_log_one_add_sub_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ log (1 + x) - log (1 - x) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx0])
  simpa using le_hasSum h 0 fun j _ ↦ by positivity

/-- `-(4 / 3) x² ≤ log (1 + x) + log (1 - x) = log (1 - x²)` for `|x| ≤ 1 / 2`, from
`log y ≥ 1 - 1 / y` and `1 / (1 - x²) ≤ 1 + (4 / 3) x²` for `x² ≤ 1 / 4`. -/
theorem neg_four_div_three_mul_sq_le_log_one_add_add_log_one_sub {x : ℝ} (hx : |x| ≤ 1 / 2) :
    -(4 / 3 * x ^ 2) ≤ log (1 + x) + log (1 - x) := by
  rw [abs_le] at hx
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have hinv : (1 - x ^ 2)⁻¹ ≤ 1 + 4 / 3 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 3 - 4 / 3 * x ^ 2)]
  rw [← log_mul (by linarith) (by linarith), show (1 + x) * (1 - x) = 1 - x ^ 2 by ring]
  linarith [one_sub_inv_le_log_of_pos hpos]

/-- The positive part of `log (1 - t + t x)` is at least `t (x - 1)⁺ / (1 + t (x - 1)⁺)`, for
`t ≥ 0`. -/
theorem mul_max_sub_one_div_le_max_log {t x : ℝ} (ht : 0 ≤ t) :
    t * max (x - 1) 0 / (1 + t * max (x - 1) 0) ≤ max (log (1 - t + t * x)) 0 := by
  rcases le_or_gt x 1 with h | h
  · simp [max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_left (sub_pos.mpr h).le]
  have hy : 0 < 1 + t * (x - 1) := by positivity
  -- `1 - 1 / y ≤ log y` for `y = 1 + t (x - 1)`
  refine le_max_of_le_left (le_of_eq_of_le ?_ (one_sub_inv_le_log_of_pos hy) |>.trans_eq ?_)
  · field_simp
    ring
  · congr 1
    ring

/-- The negative part of `log (1 - t + t x)` is at most `t (1 - x)⁺ / (1 - t)`, for `x ≥ 0` and
`t ∈ [0, 1)`. -/
theorem max_neg_log_le_mul_max_one_sub_div {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (ht1 : t < 1) :
    max (-log (1 - t + t * x)) 0 ≤ t * max (1 - x) 0 / (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp only [mul_zero, zero_div, max_le_iff, le_refl, and_true, neg_nonpos]
    exact log_nonneg (by nlinarith)
  rw [max_eq_left (sub_pos.mpr h).le]
  have hy0 : 0 < 1 - t + t * x := by nlinarith
  refine max_le ?_ (by positivity)
  -- `-log y = log y⁻¹ ≤ y⁻¹ - 1` for `y = 1 - t + t x ≥ 1 - t`
  have := log_le_sub_one_of_pos (inv_pos.mpr hy0)
  rw [log_inv] at this
  refine this.trans ?_
  rw [inv_eq_one_div, div_sub_one hy0.ne', div_le_div_iff₀ hy0 h1t]
  nlinarith [mul_nonneg (mul_nonneg ht (sub_pos.mpr h).le) (mul_nonneg ht hx)]

/-- **The inequality [LRR25, (4.5)]**: for `t > 0`,
`min (|log t|, (log t)²) / 9 ≤ log ((2 + t + t⁻¹) / 4)`. -/
theorem min_abs_log_sq_div_nine_le_log {t : ℝ} (ht : 0 < t) :
    min |log t| (log t ^ 2) / 9 ≤ log ((2 + t + t⁻¹) / 4) := by
  -- With `t = eᵘ` and `a = |u|`, `t + t⁻¹ = eᵃ + e⁻ᵃ` and `u² = a²`.
  obtain ⟨u, rfl⟩ : ∃ u, t = exp u := ⟨log t, (exp_log ht).symm⟩
  set a := |u| with ha
  have ha0 : 0 ≤ a := abs_nonneg u
  have h_sum : exp u + (exp u)⁻¹ = exp a + exp (-a) := by
    rcases abs_choice u with h | h <;> simp [ha, h, exp_neg, add_comm]
  rw [log_exp, add_assoc, h_sum, ← sq_abs u]
  have h_exp := quadratic_le_exp_of_nonneg ha0
  have h_exp_neg := add_one_le_exp (-a)
  rcases le_or_gt a 8 with h8 | h8
  · -- For `a ≤ 8`: `log ((2 + eᵃ + e⁻ᵃ) / 4) ≥ log (1 + a² / 8) ≥ a² / (8 + a²)`.
    have h1 : 1 + a ^ 2 / 8 ≤ (2 + (exp a + exp (-a))) / 4 := by nlinarith
    refine le_trans ?_ ((one_sub_inv_le_log_of_pos (by positivity)).trans
      (log_le_log (by positivity) h1))
    rw [show 1 - (1 + a ^ 2 / 8)⁻¹ = a ^ 2 / (8 + a ^ 2) by field_simp; ring,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    rcases le_or_gt a 1 with h1' | h1'
    · rw [min_eq_right (by nlinarith)]
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - a ^ 2 by nlinarith)]
    · rw [min_eq_left (by nlinarith)]
      nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr h1'.le)) (sub_nonneg.mpr h8)]
  · -- For `a > 8`: `log ((2 + eᵃ + e⁻ᵃ) / 4) ≥ log (eᵃ / 4) = a - log 4 ≥ a / 9`.
    have h1 : exp a / 4 ≤ (2 + (exp a + exp (-a))) / 4 := by linarith [exp_pos (-a)]
    have h2 := log_le_log (by positivity) h1
    rw [log_div (exp_pos a).ne' (by norm_num), log_exp] at h2
    have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    rw [min_eq_left (by nlinarith)]
    linarith

/-- The inequality [LRR25, (4.5)] at `t = a / b`: for `a, b > 0`, with `m = (a + b) / 2`,
`min (|log a - log b|, (log a - log b)²) / 9 ≤ log (m / a) + log (m / b)`. -/
theorem min_abs_log_sub_sq_div_nine_le_log_add_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min |log a - log b| ((log a - log b) ^ 2) / 9 ≤
      log ((a + b) / 2 / a) + log ((a + b) / 2 / b) := by
  have h := min_abs_log_sq_div_nine_le_log (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  refine h.trans_eq ?_
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- If `L + log ((1 - ρ) / ρ) + m log ρ ≤ D` for every `ρ ∈ (0, 1)`, for some `m ≥ 1`, then
`L ≤ D + (m log m - (m - 1) log (m - 1))`, with `0 log 0 = 0`: the supremum of
`log ((1 - ρ) / ρ) + m log ρ` over `ρ ∈ (0, 1)` is `(m - 1) log (m - 1) - m log m`. -/
theorem le_add_mul_log_sub_mul_log_of_forall_le {L D m : ℝ} (hm : 1 ≤ m)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → L + log ((1 - ρ) / ρ) + m * log ρ ≤ D) :
    L ≤ D + (m * log m - (m - 1) * log (m - 1)) := by
  rcases hm.lt_or_eq with hm | rfl
  · -- at `ρ = (m - 1) / m`, `(1 - ρ) / ρ = 1 / (m - 1)`
    have hm0 : 0 < m - 1 := by linarith
    have h1 := h ((m - 1) / m) (div_pos hm0 (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
    have e : (1 - (m - 1) / m) / ((m - 1) / m) = (m - 1)⁻¹ := by
      field_simp
      ring
    rw [e, log_inv, log_div hm0.ne' (by linarith)] at h1
    linarith
  · -- for `m = 1`, let `ρ → 0`
    have hlim : Tendsto (fun ρ : ℝ ↦ L + log (1 - ρ)) (𝓝[>] 0) (𝓝 L) := by
      have hc : ContinuousAt (fun ρ : ℝ ↦ L + log (1 - ρ)) 0 :=
        continuousAt_const.add ((continuousAt_const.sub continuousAt_id).log (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), L + log (1 - ρ) ≤ D := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ ⟨hρ0, hρ1⟩
      have h1 := h ρ hρ0 hρ1
      rw [log_div (by linarith) hρ0.ne', one_mul] at h1
      linarith
    simpa using le_of_tendsto hlim hle

end Real
