/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
# Natural numbers around an extended nonnegative real

For an extended nonnegative real `y` and `k : ℕ`, the number of natural numbers `j < k` with
`j < y` is between `y` (when `y ≤ k`) and `y + 1`, since it is `min k ⌈y⌉`. A discrete form of
the layer cake formula (`MeasureTheory.sum_measure_lt_eq_lintegral`) integrates these counts.

For positive real numbers `m` and `γ`, the difference `n * m - n.choose 2 * γ` at the natural number
`n = ⌊m / γ⌋ + 1` is at least `m ^ 2 / (2 * γ)`, the largest value of `x * m - x ^ 2 * γ / 2` over
the real numbers `x`. So an upper bound on these differences for all the natural numbers `n` is an
upper bound on `m ^ 2 / (2 * γ)`.

## Main statements

* `ENNReal.card_filter_natCast_lt_le_add_one`: `#{j < k | j < y} ≤ y + 1`.
* `ENNReal.le_card_filter_natCast_lt`: `y ≤ #{j < k | j < y}` for `y ≤ k`.
* `ENNReal.sq_div_two_mul_le_of_forall_natCast_mul_le`: if `n * m ≤ n.choose 2 * γ + a` for every
  natural number `n`, then `m ^ 2 / (2 * γ) ≤ a`.
-/

public section

open scoped NNReal

namespace ENNReal

/-- At most `y + 1` natural numbers `j < k` lie below `y`. -/
theorem card_filter_natCast_lt_le_add_one (k : ℕ) (y : ℝ≥0∞) :
    (((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < y).card : ℝ≥0∞) ≤ y + 1 := by
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  lift y to ℝ≥0 using hy
  have hsub : (Finset.range k).filter (fun j : ℕ ↦ (j : ℝ≥0∞) < y) ⊆ Finset.range ⌈y⌉₊ :=
    fun j hj ↦ Finset.mem_range.2 (Nat.lt_ceil.2 (by exact_mod_cast (Finset.mem_filter.1 hj).2))
  calc (((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < y).card : ℝ≥0∞)
      ≤ (⌈y⌉₊ : ℝ≥0) := by simpa using Finset.card_le_card hsub
    _ ≤ y + 1 := by exact_mod_cast (Nat.ceil_lt_add_one zero_le).le

/-- At least `y` natural numbers `j < k` lie below `y ≤ k`. -/
theorem le_card_filter_natCast_lt {k : ℕ} {y : ℝ≥0∞} (hy : y ≤ k) :
    y ≤ ((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < y).card := by
  lift y to ℝ≥0 using ne_top_of_le_ne_top (natCast_ne_top k) hy
  have hyk : y ≤ k := by exact_mod_cast hy
  have hsub : Finset.range ⌈y⌉₊ ⊆ (Finset.range k).filter (fun j : ℕ ↦ (j : ℝ≥0∞) < y) :=
    fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le
      (Nat.ceil_le.2 hyk)), by exact_mod_cast Nat.lt_ceil.1 (Finset.mem_range.1 hj)⟩
  calc (y : ℝ≥0∞) ≤ (⌈y⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil y
    _ ≤ ((Finset.range k).filter fun j : ℕ ↦ (j : ℝ≥0∞) < y).card := by
        simpa using Finset.card_le_card hsub

/-- If `n * m ≤ n.choose 2 * γ + a` for every natural number `n`, where `n.choose 2` is the sum of
the natural numbers below `n`, then `m ^ 2 / (2 * γ) ≤ a`. -/
theorem sq_div_two_mul_le_of_forall_natCast_mul_le {m γ a : ℝ≥0∞}
    (h : ∀ n : ℕ, n * m ≤ n.choose 2 * γ + a) : m ^ 2 / (2 * γ) ≤ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · exact le_top
  have hm : m ≠ ∞ := ne_top_of_le_ne_top ha (by simpa using h 1)
  rcases eq_or_ne γ ∞ with rfl | hγ
  · simp
  lift a to ℝ≥0 using ha
  lift m to ℝ≥0 using hm
  lift γ to ℝ≥0 using hγ
  have h' (n : ℕ) : (n * m : ℝ) ≤ n * (n - 1) / 2 * γ + a := by
    rw [← Nat.cast_choose_two]
    exact_mod_cast h n
  refine ENNReal.div_le_of_le_mul' ?_
  suffices (m ^ 2 : ℝ) ≤ 2 * γ * a by exact_mod_cast this
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- the products `n * m` are bounded, so `m = 0`
    have hm : (m : ℝ) ≤ 0 := by
      by_contra! hm
      obtain ⟨n, hn⟩ := exists_nat_gt ((a : ℝ) / m)
      have hn' := h' n
      rw [NNReal.coe_zero, mul_zero, zero_add] at hn'
      exact hn'.not_gt ((div_lt_iff₀ hm).1 hn)
    simp [le_antisymm hm m.coe_nonneg]
  · have hγ : (0 : ℝ) < γ := by positivity
    set n := ⌊(m / γ : ℝ)⌋₊ + 1
    have h1 : (m : ℝ) < n * γ := (div_lt_iff₀ hγ).1 (by simpa [n] using Nat.lt_floor_add_one _)
    have h2 : (n - 1) * γ ≤ (m : ℝ) := by
      rw [← le_div_iff₀ hγ]
      simpa [n] using Nat.floor_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2), mul_nonneg hγ.le m.coe_nonneg,
      mul_le_mul_of_nonneg_left (h' n) hγ.le]

end ENNReal
