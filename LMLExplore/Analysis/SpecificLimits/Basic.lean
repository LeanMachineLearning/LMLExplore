/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ratios to `n` of near-linear sequences, the geometric weights `2⁻¹ ^ (n + 1)`, and tails of series

A real sequence `u` that stays within a fixed distance `c` of the linear sequence `n ↦ n w`
satisfies `u n / n → w`. Numbers of pulls of bandit algorithms that track static proportions `w`
up to a bounded error have this form, and so does the number `n / m` of complete blocks of `m`
terms among the first `n`.

## Main statements

* `LMLExplore.tendsto_div_natCast_of_abs_sub_mul_le`: if `|u n - n w| ≤ c` for every `n`, then
  `u n / n → w`.
* `LMLExplore.tendsto_nat_div_div_atTop`: the number `n / m` of complete blocks of `m` among the
  first `n` natural numbers satisfies `(n / m) / n → 1 / m` (both sides are `0` when `m = 0`).
* `ENNReal.tsum_geometric_two_add_one`: the weights `2⁻¹ ^ (n + 1)` sum to `1` in `ℝ≥0∞`, so
  they weight a countable mixture, for instance of e-variables.
* `ENNReal.exists_tsum_tsum_nat_add_lt`: for countably many series `f k` in `ℝ≥0∞` with finite
  sums and `ε ≠ 0`, there are starting indices `N k` with `∑' k, ∑' s, f k (s + N k) < ε`: a
  countable family of events, each with a summable sequence of probabilities, considered only from
  a starting index on, fails a finite expected number of times.
* `ENNReal.tsum_comp_nat_div`: `∑' n, f (n / m) = m * ∑' k, f k` in `ℝ≥0∞` for `m ≠ 0`, as each
  `k` is the number `n / m` of complete blocks of `m` among the first `n` for `m` values of `n`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace LMLExplore

/-- If `|u n - n w| ≤ c` for every `n`, then `u n / n → w`. -/
theorem tendsto_div_natCast_of_abs_sub_mul_le {u : ℕ → ℝ} {w c : ℝ}
    (h : ∀ n : ℕ, |u n - n * w| ≤ c) : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ ↦ (u n - n * w) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (h n) n.cast_nonneg
  have h1 : Tendsto (fun n : ℕ ↦ (u n - n * w) / n + w) atTop (𝓝 w) := by
    simpa using h0.add_const w
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn), sub_add_cancel]

/-- The number of complete blocks of `m` terms among the first `n`, divided by `n`, tends to
`1 / m`: for `m ≠ 0`, `n / m` is within distance `1` of `n / m` computed in `ℝ`, and for `m = 0`
both sides are `0` (as `n / 0 = 0` and `0⁻¹ = 0`). -/
theorem tendsto_nat_div_div_atTop {m : ℕ} :
    Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (m : ℝ)⁻¹) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  refine tendsto_div_natCast_of_abs_sub_mul_le (c := 1) fun n ↦ ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  -- `(n / m) * m ≤ n < (n / m) * m + m`
  have h1 : ((n / m : ℕ) : ℝ) ≤ n * (m : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self n m
  have h2 : (n : ℝ) * (m : ℝ)⁻¹ < (n / m : ℕ) + 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hm', add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add (Nat.pos_of_ne_zero hm)
  rw [abs_le]
  constructor <;> linarith

end LMLExplore

namespace ENNReal

/-- The geometric weights `2⁻¹ ^ (n + 1)` sum to `1` in `ℝ≥0∞`. -/
theorem tsum_geometric_two_add_one : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp [ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]

/-- **Tails of countably many series.** For countably many series `f k` in `ℝ≥0∞` with finite sums
and `ε ≠ 0`, there are starting indices `N k` such that the sum over `k` of the tails
`∑' s, f k (s + N k)` is less than `ε`. -/
theorem exists_tsum_tsum_nat_add_lt {ι : Type*} [Countable ι] (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ k, ∑' s, f k s ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ι → ℕ, ∑' k, ∑' s, f k (s + N k) < ε := by
  -- a positive budget `δ k` for each series, of sum less than `ε`
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_sum_of_countable' hε ι
  -- the tail of the series `k` is below `δ k` from some starting index on
  choose N hN using fun k ↦
    ((tendsto_sum_nat_add (f k) (hf k)).eventually (gt_mem_nhds (hδ k))).exists
  exact ⟨N, (tsum_le_tsum fun k ↦ (hN k).le).trans_lt hδε⟩

/-- For `m ≠ 0`, `∑' n, f (n / m) = m * ∑' k, f k` in `ℝ≥0∞`: each `k` is `n / m` for `m` values
of `n`. -/
theorem tsum_comp_nat_div {m : ℕ} (hm : m ≠ 0) (f : ℕ → ℝ≥0∞) :
    ∑' n, f (n / m) = m * ∑' k, f k := by
  have := NeZero.mk hm
  -- reindex by `n ↦ (n / m, n % m)`
  rw [← (Nat.divModEquiv m).symm.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk (i : Fin m) : (k * m + i) / m = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hm), Nat.div_eq_of_lt i.isLt,
      zero_add]
  simp [hk]

end ENNReal
