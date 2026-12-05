/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.NNReal.Basic

/-!
# The natural numbers below an extended nonnegative real

For an extended nonnegative real `y` and `k : ℕ`, the number of natural numbers `j < k` with
`j < y` is between `y` (when `y ≤ k`) and `y + 1`, since it is `min k ⌈y⌉`. A discrete form of
the layer cake formula (`MeasureTheory.sum_measure_lt_eq_lintegral`) integrates these counts.

## Main statements

* `ENNReal.card_filter_natCast_lt_le_add_one`: `#{j < k | j < y} ≤ y + 1`.
* `ENNReal.le_card_filter_natCast_lt`: `y ≤ #{j < k | j < y}` for `y ≤ k`.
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

end ENNReal
