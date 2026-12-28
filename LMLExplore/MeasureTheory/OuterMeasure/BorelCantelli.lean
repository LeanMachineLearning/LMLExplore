/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Families of sets of finite total measure

The first Borel–Cantelli lemma is about sets `s i` with `∑' i, μ (s i) ≠ ∞`. Such families are
stable under unions, index by index. In terms of good events, whose complements have a finite total
measure, they are stable under intersections: finitely many properties that each hold on good events
hold together on good events.

## Main statements

* `MeasureTheory.tsum_measure_union_ne_top`: if `∑' i, μ (s i)` and `∑' i, μ (t i)` are finite, so
  is `∑' i, μ (s i ∪ t i)`.
* `MeasureTheory.tsum_measure_compl_inter_ne_top`: if `∑' i, μ (s i)ᶜ` and `∑' i, μ (t i)ᶜ` are
  finite, so is `∑' i, μ (s i ∩ t i)ᶜ`.
  `MeasureTheory.tsum_measure_compl_inter_ne_top_of_mem_ae` is the case of a constant set `t` that
  contains almost every point.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α ι F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {μ : F} {s t : ι → Set α}

/-- The unions `s i ∪ t i` of two families of sets of finite total measure have a finite total
measure. -/
theorem tsum_measure_union_ne_top (hs : ∑' i, μ (s i) ≠ ∞) (ht : ∑' i, μ (t i) ≠ ∞) :
    ∑' i, μ (s i ∪ t i) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hs, ht⟩) ?_
  rw [← tsum_add]
  exact tsum_le_tsum fun i ↦ measure_union_le _ _

/-- If the complements of the sets `s i` and those of the sets `t i` have a finite total measure,
so do the complements of the intersections `s i ∩ t i`. -/
theorem tsum_measure_compl_inter_ne_top (hs : ∑' i, μ (s i)ᶜ ≠ ∞) (ht : ∑' i, μ (t i)ᶜ ≠ ∞) :
    ∑' i, μ (s i ∩ t i)ᶜ ≠ ∞ := by
  simpa only [Set.compl_inter] using tsum_measure_union_ne_top hs ht

/-- If `∑' i, μ (s i)ᶜ` is finite and `t` contains almost every point, then `∑' i, μ (s i ∩ t)ᶜ` is
finite. -/
theorem tsum_measure_compl_inter_ne_top_of_mem_ae {t : Set α} (hs : ∑' i, μ (s i)ᶜ ≠ ∞)
    (ht : t ∈ ae μ) : ∑' i, μ (s i ∩ t)ᶜ ≠ ∞ :=
  tsum_measure_compl_inter_ne_top hs (by simp [mem_ae_iff.1 ht])

end MeasureTheory
