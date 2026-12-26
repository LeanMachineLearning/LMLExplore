/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CompleteLattice

/-!
# Suprema of directed families of measures

The supremum of a family of measures in the complete lattice of measures is in general larger, on a
measurable set, than the supremum of the values of the measures. The two are equal for a directed
family, in particular for an increasing sequence `μs n`: its supremum is then the setwise limit of
the sequence.

## Main statements

* `MeasureTheory.Measure.iSup_apply_of_directed`: for a directed family of measures `μs i` and a
  measurable set `s`, `(⨆ i, μs i) s = ⨆ i, μs i s`.
* `MeasureTheory.Measure.le_of_monotone_of_tendsto`: the setwise limit of a monotone family of
  measures is above its members.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {α ι : Type*} {mα : MeasurableSpace α} {μs : ι → Measure α}

/-- **The supremum of a directed family of measures** is computed setwise on the measurable
sets. -/
theorem iSup_apply_of_directed (h : Directed (· ≤ ·) μs) {s : Set α} (hs : MeasurableSet s) :
    (⨆ i, μs i) s = ⨆ i, μs i s := by
  -- the setwise supremum is a measure `ρ`, which is above every `μs i`
  let ρ : Measure α := Measure.ofMeasurable (fun t _ ↦ ⨆ i, μs i t) (by simp) fun f hf hd ↦ by
    simp_rw [measure_iUnion hd hf, tsum_eq_iSup_sum]
    rw [iSup_comm]
    refine iSup_congr fun F ↦ (ENNReal.finsetSum_iSup fun i j ↦ ?_).symm
    obtain ⟨k, hik, hjk⟩ := h i j
    exact ⟨k, fun n ↦ ⟨hik (f n), hjk (f n)⟩⟩
  have hρ : ⨆ i, μs i ≤ ρ := iSup_le fun i ↦ Measure.le_iff.2 fun t ht ↦ by
    rw [Measure.ofMeasurable_apply t ht]
    exact le_iSup (fun i ↦ μs i t) i
  exact le_antisymm ((hρ s).trans_eq (Measure.ofMeasurable_apply s hs))
    (iSup_le fun i ↦ le_iSup μs i s)

/-- If a monotone family of measures `μs i`, indexed by a directed preorder, converges to `μ` on
every measurable set, then `μs i ≤ μ` for every `i`. -/
theorem le_of_monotone_of_tendsto [Preorder ι] [IsDirectedOrder ι] {μ : Measure α}
    (hμs : Monotone μs) (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) atTop (𝓝 (μ s)))
    (i : ι) : μs i ≤ μ :=
  Measure.le_iff.2 fun s hs ↦ Monotone.ge_of_tendsto (fun _ _ hij ↦ hμs hij s) (hμ s hs) i

end MeasureTheory.Measure
