/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.UniformSpace.Compact

/-!
# Closedness of the set of functions dominated by a continuous family

Let `Φ : T → ι → ℝ` be a family of real functions on `ι`, continuous for the product topology. The
set of the functions `v` with `v ≤ Φ t` for some `t` is closed as soon as, for a finite set `s` of
coordinates and every bound `R`, the parameters `t` of the dominating elements of the functions
bounded by `R` on `s` lie in a compact set: the set is then locally the projection of a closed
subset of a product with a compact factor.

## Main statements

* `LMLExplore.isClosed_setOf_exists_le`: the closedness criterion above.

## References

* The criterion is adapted from the closed-cone step of the Lean proof in
  `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
  `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) of the paper
  project `RemyDegenne/evalues_research`.
-/

public section

open Set

namespace LMLExplore

/-- The set of functions dominated by a continuous family `Φ` is closed, when, for a finite set `s`
of coordinates, the parameters of the dominating elements of the functions bounded on `s` lie in a
compact set. -/
theorem isClosed_setOf_exists_le {ι T : Type*} [TopologicalSpace T] {Φ : T → ι → ℝ}
    (hΦ : Continuous Φ) {s : Finset ι}
    (hK : ∀ R : ℝ, ∃ K : Set T, IsCompact K ∧
      ∀ t (v : ι → ℝ), (∀ i ∈ s, |v i| ≤ R) → v ≤ Φ t → t ∈ K) :
    IsClosed {v : ι → ℝ | ∃ t, v ≤ Φ t} := by
  refine closure_subset_iff_isClosed.1 fun w hw ↦ ?_
  obtain ⟨K, hKc, hKmem⟩ := hK (∑ i ∈ s, |w i| + 1)
  -- the functions dominated through a parameter of `K` form a closed set
  have hKcl : IsClosed {v : ι → ℝ | ∃ t ∈ K, v ≤ Φ t} :=
    (isClosed_le continuous_fst (hΦ.comp continuous_snd)).relPreimage_of_isCompact hKc
  -- near `w` on `s`, every dominated function is dominated through a parameter of `K`
  set U : Set (ι → ℝ) := ⋂ i ∈ s, {v | |v i - w i| < 1}
  have hU : IsOpen U := isOpen_biInter_finset fun i _ ↦
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hwU : w ∈ U := mem_iInter₂.2 fun i _ ↦ by simp
  have hsub : U ∩ {v | ∃ t, v ≤ Φ t} ⊆ {v | ∃ t ∈ K, v ≤ Φ t} := by
    rintro v ⟨hv, t, ht⟩
    refine ⟨t, hKmem t v (fun i hi ↦ ?_) ht, ht⟩
    have h1 : |w i| ≤ ∑ j ∈ s, |w j| :=
      Finset.single_le_sum (f := fun j ↦ |w j|) (fun _ _ ↦ abs_nonneg _) hi
    have h2 : |v i - w i| < 1 := mem_iInter₂.1 hv i hi
    linarith [abs_sub_abs_le_abs_sub (v i) (w i)]
  obtain ⟨t, -, ht⟩ := hKcl.closure_subset (closure_mono hsub (hU.inter_closure ⟨hwU, hw⟩))
  exact ⟨t, ht⟩

end LMLExplore
