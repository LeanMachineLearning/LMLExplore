/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Data.Finset.Order
import Mathlib.Order.Zorn
import Mathlib.Topology.UniformSpace.Compact

/-!
# Maximal elements of compact sets, and vectors dominated by a continuous family

In a preordered space whose intervals `Ici a` are closed, such as a product of copies of `ℝ`, every
element of a compact set is below an element that is maximal in the set: by Zorn's lemma, as the
sets of the elements above the members of a chain have the finite intersection property.

Let `Φ : T → ι → ℝ` be a continuous family of vectors, with `ι` finite. The set of the vectors `v`
with `v ≤ Φ t` for some `t` is closed as soon as, for every bound `R`, the parameters `t` of the
dominating elements of the vectors bounded by `R` lie in a compact set: the set is then locally
the projection of a closed subset of a product with a compact factor.

## Main statements

* `IsCompact.exists_le_maximal`: every element of a compact set is below a maximal element of the
  set.
* `LMLExplore.isClosed_setOf_exists_le`: the closedness criterion above.

## References

* The criterion is adapted from the closed-cone step of the Lean proof in
  `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
  `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) of the paper
  project `RemyDegenne/evalues_research`.
-/

public section

open Set

/-- In a preordered space whose intervals `Ici a` are closed, every element `a` of a compact set
`s` is below an element of `s` that is maximal in `s`. -/
theorem IsCompact.exists_le_maximal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] {s : Set α} (hs : IsCompact s) {a : α} (ha : a ∈ s) :
    ∃ m, a ≤ m ∧ Maximal (· ∈ s) m := by
  refine zorn_le_nonempty₀ s (fun c hcs hc y hy ↦ ?_) a ha
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  -- the sets `s ∩ Ici z`, `z ∈ c`, have the finite intersection property, as `c` is a chain
  obtain ⟨ub, hub, hle⟩ := hs.inter_iInter_nonempty (fun z : c ↦ Ici (z : α))
    (fun _ ↦ isClosed_Ici) fun u ↦ by
      obtain ⟨z, hz⟩ := (directedOn_iff_directed.1 hc.directedOn).finset_le u
      exact ⟨z, hcs z.property, mem_iInter₂.2 fun i hi ↦ hz i hi⟩
  exact ⟨ub, hub, fun z hz ↦ mem_iInter.1 hle ⟨z, hz⟩⟩

namespace LMLExplore

/-- The set of vectors dominated by a continuous family `Φ` is closed, when the parameters of the
dominating elements of bounded vectors lie in a compact set. -/
theorem isClosed_setOf_exists_le {ι T : Type*} [Finite ι] [TopologicalSpace T]
    {Φ : T → ι → ℝ} (hΦ : Continuous Φ)
    (hK : ∀ R : ℝ, ∃ K : Set T, IsCompact K ∧
      ∀ t (v : ι → ℝ), (∀ i, |v i| ≤ R) → v ≤ Φ t → t ∈ K) :
    IsClosed {v : ι → ℝ | ∃ t, v ≤ Φ t} := by
  have := Fintype.ofFinite ι
  refine closure_subset_iff_isClosed.1 fun w hw ↦ ?_
  obtain ⟨K, hKc, hKmem⟩ := hK (‖w‖ + 1)
  -- the vectors dominated through a parameter of `K` form a closed set
  have hKcl : IsClosed {v : ι → ℝ | ∃ t ∈ K, v ≤ Φ t} :=
    (isClosed_le continuous_fst (hΦ.comp continuous_snd)).relPreimage_of_isCompact hKc
  -- near `w`, every dominated vector is dominated through a parameter of `K`
  have hsub : Metric.ball w 1 ∩ {v | ∃ t, v ≤ Φ t} ⊆ {v | ∃ t ∈ K, v ≤ Φ t} := by
    rintro v ⟨hv, t, ht⟩
    refine ⟨t, hKmem t v (fun i ↦ ?_) ht, ht⟩
    have h1 := norm_le_pi_norm v i
    have h2 := norm_sub_norm_le v w
    rw [Metric.mem_ball, dist_eq_norm] at hv
    rw [← Real.norm_eq_abs]
    linarith
  obtain ⟨t, -, ht⟩ := hKcl.closure_subset
    (closure_mono hsub (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hw⟩))
  exact ⟨t, ht⟩

end LMLExplore
