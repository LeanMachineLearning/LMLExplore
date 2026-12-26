/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A union bound over the iterates of a measure-preserving map

Let `f` be a self-map that preserves the measure `μ`. The preimages of a null measurable set `u`
under the iterates of `f` have the same measure as `u`, so the set of the points that `f` takes into
`u` in fewer than `n` steps has measure at most `n * μ u`.

## Main statements

* `MeasureTheory.MeasurePreserving.measure_le_mul_of_forall_exists_iterate_mem`: if every point of
  `s` has one of its first `n` iterates `x, f x, …, f^[n - 1] x` in the null measurable set `u`,
  then `μ s ≤ n * μ u`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Probability/Independence/CycleLemma.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the map is the cyclic shift of independent
identically distributed variables.
-/

public section

namespace MeasureTheory

/-- **A union bound over the iterates of a measure-preserving map.** Let `f` preserve the measure
`μ`. If every point `x` of `s` has one of its first `n` iterates `x, f x, …, f^[n - 1] x` in the
null measurable set `u`, then `μ s ≤ n * μ u`. -/
theorem MeasurePreserving.measure_le_mul_of_forall_exists_iterate_mem {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → α} (hf : MeasurePreserving f μ μ) {s u : Set α}
    (hu : NullMeasurableSet u μ) {n : ℕ} (h : ∀ x ∈ s, ∃ k < n, f^[k] x ∈ u) :
    μ s ≤ n * μ u := by
  calc μ s ≤ μ (⋃ k ∈ Finset.range n, f^[k] ⁻¹' u) :=
        measure_mono fun x hx ↦ by simpa using h x hx
    _ ≤ ∑ k ∈ Finset.range n, μ (f^[k] ⁻¹' u) := measure_biUnion_finset_le _ _
    _ = n * μ u := by simp [(hf.iterate _).measure_preimage hu]

end MeasureTheory
