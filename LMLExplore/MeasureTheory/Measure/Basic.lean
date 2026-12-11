/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Comparing the measures of an event relative to two nested sets

For measurable sets `B ⊆ C` such that the points of `C \ B` all lie in `A` as soon as `A` meets
`B`, the proportion of `B` that `A` occupies is at most the proportion of `C` that it occupies:
`μ (A ∣ B) ≤ μ (A ∣ C)`, stated without division as `μ (A ∩ B) * μ C ≤ μ (A ∩ C) * μ B`.

## Main statements

* `MeasureTheory.measure_inter_mul_le_of_sdiff_subset`: `μ (A ∩ B) * μ C ≤ μ (A ∩ C) * μ B` for
  measurable `B ⊆ C` such that `C \ B ⊆ A` as soon as `A` meets `B`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A conditional probability that grows with the conditioning event**: for measurable sets
`B ⊆ C` such that `C \ B ⊆ A` as soon as `A` meets `B`, `μ (A ∣ B) ≤ μ (A ∣ C)`, in the
cross-multiplied form `μ (A ∩ B) * μ C ≤ μ (A ∩ C) * μ B`. -/
theorem measure_inter_mul_le_of_sdiff_subset {A B C : Set Ω} (hBC : B ⊆ C) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (h : (A ∩ B).Nonempty → C \ B ⊆ A) :
    μ (A ∩ B) * μ C ≤ μ (A ∩ C) * μ B := by
  rcases (A ∩ B).eq_empty_or_nonempty with hAB | hAB
  · simp [hAB]
  have hPC : μ C ≤ μ B + μ (C \ B) := by
    rw [add_comm]
    exact (measure_mono (Set.subset_sdiff_union C B)).trans (measure_union_le _ _)
  have hPAC : μ (A ∩ B) + μ (C \ B) ≤ μ (A ∩ C) := by
    rw [← measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) (hC.diff hB)]
    exact measure_mono (Set.union_subset (Set.inter_subset_inter_right _ hBC)
      (Set.subset_inter (h hAB) Set.sdiff_subset))
  calc μ (A ∩ B) * μ C ≤ μ (A ∩ B) * (μ B + μ (C \ B)) := by gcongr
    _ ≤ μ (A ∩ B) * μ B + μ B * μ (C \ B) := by
        rw [mul_add]
        have : μ (A ∩ B) ≤ μ B := measure_mono Set.inter_subset_right
        gcongr
    _ = (μ (A ∩ B) + μ (C \ B)) * μ B := by ring
    _ ≤ μ (A ∩ C) * μ B := by gcongr

end MeasureTheory
