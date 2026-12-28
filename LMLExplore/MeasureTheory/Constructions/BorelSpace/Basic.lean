/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LMLExplore.Topology.Compactness.SigmaCompact

/-!
# Null-measurable sets for the image of a measure

Mathlib's `nullMeasurableSet_of_null_frontier` says that a set with a null frontier is
null-measurable. For the image of a measure `μ` by a continuous map `f`, it is enough that the
frontier of the preimage `f ⁻¹' s` is null for `μ`, a weaker condition: if `f` is constant, every
set `s` satisfies it.

## Main statements

* `MeasureTheory.nullMeasurableSet_map_of_null_frontier_preimage`: for `f` continuous on a
  σ-compact pseudometrizable space, a set `s` such that `μ (frontier (f ⁻¹' s)) = 0` is
  null-measurable for `μ.map f`.
-/

public section

open Set

namespace MeasureTheory

/-- Let `f` be a continuous map from a σ-compact pseudometrizable space to a Hausdorff space. If the
frontier of the preimage `f ⁻¹' s` is null for `μ`, then `s` is null-measurable for `μ.map f`. -/
theorem nullMeasurableSet_map_of_null_frontier_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Continuous f) {s : Set Y}
    (hs : μ (frontier (f ⁻¹' s)) = 0) : NullMeasurableSet s (μ.map f) := by
  -- The image of an open set is σ-compact, hence measurable.
  have hmeas {U : Set X} (hU : IsOpen U) : MeasurableSet (f '' U) := by
    obtain ⟨K, hK, hKU⟩ := hU.isSigmaCompact.image hf
    exact hKU ▸ .iUnion fun n ↦ (hK n).measurableSet
  -- `V ⊆ s` and `W ⊆ sᶜ`, and the preimage of the complement of `V ∪ W` is in the frontier.
  set V := f '' interior (f ⁻¹' s)
  set W := f '' interior (f ⁻¹' s)ᶜ
  have hV : V ⊆ s := image_subset_iff.2 interior_subset
  have hW : W ⊆ sᶜ := image_subset_iff.2 interior_subset
  have hnull : μ.map f (V ∪ W)ᶜ = 0 := by
    rw [Measure.map_apply hf.measurable
      ((hmeas isOpen_interior).union (hmeas isOpen_interior)).compl]
    refine measure_mono_null (fun x hx ↦ ?_) hs
    by_contra h
    rw [← mem_compl_iff, compl_frontier_eq_union_interior] at h
    exact hx (h.imp (mem_image_of_mem f) (mem_image_of_mem f))
  refine ⟨V, hmeas isOpen_interior, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
  rw [notMem_compl_iff] at hy
  exact ⟨fun hys ↦ hy.resolve_right fun h ↦ hW h hys, fun h ↦ hV h⟩

end MeasureTheory
