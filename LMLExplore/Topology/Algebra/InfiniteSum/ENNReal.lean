/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tails of countably many series in `ℝ≥0∞`

The tails `∑' s, f (s + N)` of a series in `ℝ≥0∞` with a finite sum tend to `0`
(`ENNReal.tendsto_sum_nat_add`). For countably many series with finite sums, the starting indices
can therefore be chosen so that the sum of all the tails is as small as wanted. This is the
diagonal choice of a schedule: a countable family of events, each with a summable sequence of
probabilities, is considered only from a starting index on, so that all of them together fail
with a finite expected number of times.

## Main statements

* `ENNReal.exists_tsum_tsum_nat_add_lt`: for countably many series `f k` in `ℝ≥0∞` with finite
  sums and `ε ≠ 0`, there are starting indices `N k` with `∑' k, ∑' s, f k (s + N k) < ε`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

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

end ENNReal
