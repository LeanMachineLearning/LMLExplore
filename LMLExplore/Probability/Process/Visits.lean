/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Process.Filtration

/-!
# The expected number of the events of an adapted sequence that occur

Let `B 0, B 1, …` be events adapted to a filtration `ℱ`, for instance the visits `{X t ∈ s}` of an
adapted process to a set. The expected number of them that occur is `∑ t, μ (B t)`. Suppose that,
given the past of a time `u` at which `B u` occurs, the event `B (u + m)` occurs with probability at
most `a m`. Then the expected number of the events that occur is at most `∑ m, a m` times the
probability that one of them occurs: the events are counted from the first of them that occurs.

The bound given the past is stated on the events `F` of the past, `F ∈ ℱ u` with `F ⊆ B u`, as
`μ (F ∩ B (u + m)) ≤ a m * μ F`. It thus needs no conditional probability, and holds for any
measure.

## Main statements

* `MeasureTheory.tsum_measure_le_tsum_mul_measure_iUnion`: the bound
  `∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t)`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Expected number of visits.** Let the events `B t` be adapted to a filtration `ℱ`, and suppose
that `μ (F ∩ B (u + m)) ≤ a m * μ F` for all times `u`, `m` and every event `F ⊆ B u` of `ℱ u`:
given the past and `B u`, the event `B (u + m)` has probability at most `a m`. Then
`∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t)`. -/
theorem tsum_measure_le_tsum_mul_measure_iUnion {B : ℕ → Set Ω}
    (hB : ∀ t, MeasurableSet[ℱ t] (B t)) {a : ℕ → ℝ≥0∞}
    (h : ∀ u m F, MeasurableSet[ℱ u] F → F ⊆ B u → μ (F ∩ B (u + m)) ≤ a m * μ F) :
    ∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t) := by
  -- `G u` is the event that `B u` is the first of the events that occurs
  obtain ⟨G, hGdef⟩ : ∃ G, G = disjointed B := ⟨_, rfl⟩
  have hG_eq (u : ℕ) : G u = B u \ ⋃ v ∈ Finset.Iio u, B v := by
    rw [hGdef, disjointed_apply, Finset.sup_set_eq_biUnion]
  have hG (u : ℕ) : MeasurableSet[ℱ u] (G u) := by
    rw [hG_eq]
    exact (hB u).diff (Finset.measurableSet_biUnion _ fun v hv ↦
      ℱ.mono (Finset.mem_Iio.1 hv).le _ (hB v))
  have hG_iUnion : ⋃ u, G u = ⋃ t, B t := by rw [hGdef, iUnion_disjointed]
  -- the events that occur are counted from the first one
  have hcount (u : ℕ) : ∑' t, μ (G u ∩ B t) ≤ (∑' m, a m) * μ (G u) := by
    have h0 (t : ℕ) (ht : t ∈ Finset.range u) : μ (G u ∩ B t) = 0 := by
      have hdisj : Disjoint (G u) (B t) := hG_eq u ▸ disjoint_sdiff_left.mono_right
        (subset_biUnion_of_mem (u := B) (Finset.mem_Iio.2 (Finset.mem_range.1 ht)))
      rw [hdisj.inter_eq, measure_empty]
    rw [← Summable.sum_add_tsum_nat_add' (k := u) CompleteLattice.summable,
      Finset.sum_eq_zero h0, zero_add, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun m ↦ by
      simpa only [add_comm m u] using h u m (G u) (hG u) (hG_eq u ▸ sdiff_subset)
  calc ∑' t, μ (B t)
  _ ≤ ∑' t, ∑' u, μ (G u ∩ B t) := by
    refine tsum_le_tsum fun t ↦ (measure_mono ?_).trans (measure_iUnion_le _)
    rw [← iUnion_inter, hG_iUnion]
    exact subset_inter (subset_iUnion B t) subset_rfl
  _ = ∑' u, ∑' t, μ (G u ∩ B t) := tsum_comm
  _ ≤ ∑' u, (∑' m, a m) * μ (G u) := tsum_le_tsum hcount
  _ = (∑' m, a m) * μ (⋃ t, B t) := by
    rw [ENNReal.tsum_mul_left, ← hG_iUnion,
      measure_iUnion (hGdef ▸ disjoint_disjointed B) fun u ↦ ℱ.le u _ (hG u)]

end MeasureTheory
