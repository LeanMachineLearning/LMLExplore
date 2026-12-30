/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Real powers

Complements to `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`: the largest of two powers with
exponents at the same distance from `ρ`, the monotonicity in `n` of `(1 + q / n) ^ n`, which is
at most its limit `exp q`, and the sum of the powers of the numbers `b ^ k ≤ n`.

## Main statements

* `Real.max_rpow_add_rpow_sub`: `max (r ^ (ρ + δ)) (r ^ (ρ - δ)) = exp (ρ * log r + δ * |log r|)`
  for `r > 0` and `δ ≥ 0`.
* `Real.max_one_rpow_le_one_add_rpow`: `max 1 r ^ p ≤ 1 + r ^ p` for `r ≥ 0` and `p ≥ 0`.
* `Real.one_add_div_rpow_le_one_add_div_rpow`: `(1 + q / m) ^ m ≤ (1 + q / n) ^ n` for `0 ≤ m ≤ n`
  and `q ≥ -m`.
* `Real.one_add_div_rpow_le_exp`: `(1 + q / n) ^ n ≤ exp q` for `n ≥ 0` and `q ≥ -n`.
* `Real.sum_range_natLog_pow_rpow_le`: `∑ (b ^ k) ^ p`, over the `k` with `b ^ k ≤ n`, is at most
  `((b n) ^ p - 1) / (b ^ p - 1)`, for natural numbers `b > 1` and `n ≠ 0`, and `p > 0`.

## Implementation notes

The two bounds of `(1 + q / n) ^ n` are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace Real

/-- The largest of the powers `ρ + δ` and `ρ - δ` of `r > 0`, for `δ ≥ 0`, is
`exp (ρ * log r + δ * |log r|)`. -/
theorem max_rpow_add_rpow_sub {r : ℝ} (hr : 0 < r) (ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    max (r ^ (ρ + δ)) (r ^ (ρ - δ)) = exp (ρ * log r + δ * |log r|) := by
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hδ, ← max_add_add_left, exp_monotone.map_max]
  simp only [rpow_def_of_pos hr]
  ring_nf

/-- For `r ≥ 0` and `p ≥ 0`, `max 1 r ^ p ≤ 1 + r ^ p`. -/
theorem max_one_rpow_le_one_add_rpow {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) :
    max 1 r ^ p ≤ 1 + r ^ p := by
  rw [rpow_max zero_le_one hr hp, one_rpow]
  exact max_le_add_of_nonneg zero_le_one (rpow_nonneg hr p)

/-- For real exponents `0 ≤ m ≤ n` and `q ≥ -m`, `(1 + q / m) ^ m ≤ (1 + q / n) ^ n`. -/
theorem one_add_div_rpow_le_one_add_div_rpow {q m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (hq : -m ≤ q) : (1 + q / m) ^ m ≤ (1 + q / n) ^ n := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [rpow_zero]
    have : 0 ≤ q := by simpa using hq
    exact one_le_rpow (le_add_of_nonneg_right (by positivity)) hmn
  have hn : 0 < n := hm.trans_le hmn
  have hqm : 0 ≤ 1 + q / m := by linarith [(le_div_iff₀ hm).2 ((neg_one_mul m).trans_le hq)]
  have hqn : -1 ≤ q / n := (le_div_iff₀ hn).2 (by linarith)
  calc (1 + q / m) ^ m = (1 + n / m * (q / n)) ^ m := by field_simp
    _ ≤ ((1 + q / n) ^ (n / m)) ^ m := by
      refine rpow_le_rpow (hqm.trans_eq (by field_simp)) ?_ hm.le
      exact one_add_mul_self_le_rpow_one_add hqn ((one_le_div hm).2 hmn)
    _ = (1 + q / n) ^ n := by rw [← rpow_mul (by linarith), div_mul_cancel₀ _ hm.ne']

/-- For a real exponent `n ≥ 0` and `q ≥ -n`, `(1 + q / n) ^ n ≤ exp q`. -/
theorem one_add_div_rpow_le_exp {q n : ℝ} (hn : 0 ≤ n) (hq : -n ≤ q) :
    (1 + q / n) ^ n ≤ exp q := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using hq
  have hqn : -1 ≤ q / n := (le_div_iff₀ hn).2 (by linarith)
  calc (1 + q / n) ^ n ≤ exp (q / n) ^ n := by
        refine rpow_le_rpow (by linarith) ?_ hn.le
        linarith [add_one_le_exp (q / n)]
    _ = exp q := by rw [← exp_mul, div_mul_cancel₀ _ hn.ne']

/-- For natural numbers `b > 1` and `n ≠ 0`, and a real exponent `p > 0`, the sum of the powers
`(b ^ k) ^ p` over the `k ≤ Nat.log b n`, that is, over the `k` with `b ^ k ≤ n`, is at most
`((b n) ^ p - 1) / (b ^ p - 1)`. -/
theorem sum_range_natLog_pow_rpow_le {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) {p : ℝ} (hp : 0 < p) :
    ∑ k ∈ Finset.range (Nat.log b n + 1), ((b : ℝ) ^ k) ^ p ≤
      ((b * n : ℝ) ^ p - 1) / ((b : ℝ) ^ p - 1) := by
  have hbp : 1 < (b : ℝ) ^ p := one_lt_rpow (mod_cast hb) hp
  have h (k : ℕ) : ((b : ℝ) ^ k) ^ p = ((b : ℝ) ^ p) ^ k :=
    (rpow_pow_comm b.cast_nonneg p k).symm
  have hlog : (b : ℝ) ^ Nat.log b n ≤ n := mod_cast Nat.pow_log_le_self b hn
  simp only [h]
  rw [geom_sum_eq hbp.ne', ← h, pow_succ']
  have := sub_pos.2 hbp
  gcongr

end Real
