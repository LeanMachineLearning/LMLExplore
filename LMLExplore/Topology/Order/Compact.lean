/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Finset.Order
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Compact sets in ordered spaces: maximal elements, infima, domination by a continuous family

In a preordered space whose intervals `Ici a` are closed, such as a product of copies of `ℝ`, every
element of a compact set is below an element that is maximal in the set: by Zorn's lemma, as the
sets of the elements above the members of a chain have the finite intersection property.

The infimum over a compact set of a function jointly continuous in a parameter and the variable is
continuous in the parameter. Mathlib has this for parameters in the whole space
(`IsCompact.continuous_sInf`); here the parameter ranges over a set.

Let `Φ : T → ι → ℝ` be a family of real functions on `ι`, continuous for the product topology. The
set of the functions `v` with `v ≤ Φ t` for some `t` is closed as soon as, for a finite set `s` of
coordinates and every bound `R`, the parameters `t` of the dominating elements of the functions
bounded by `R` on `s` lie in a compact set: the set is then locally the projection of a closed
subset of a product with a compact factor.

## Main statements

* `IsCompact.exists_le_maximal`: every element of a compact set is below a maximal element of the
  set.
* `IsCompact.continuousOn_sInf`: continuity on a set `s` of `x ↦ inf_{y ∈ K} f x y`, for `K` compact
  and `f` continuous on `s ×ˢ K`.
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

/-- The infimum `x ↦ inf_{y ∈ K} f x y` over a compact set `K` of a function `f` jointly continuous
on `s ×ˢ K` is continuous on `s`. This is Mathlib's `IsCompact.continuous_sInf` within a set. -/
theorem IsCompact.continuousOn_sInf {α β γ : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {f : γ → β → α} {K : Set β} {s : Set γ} (hK : IsCompact K) (hf : ContinuousOn ↿f (s ×ˢ K)) :
    ContinuousOn (fun x ↦ sInf (f x '' K)) s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf' : Continuous ↿fun (x : s) (y : K) ↦ f x y :=
    hf.comp_continuous (f := fun p : s × K ↦ ((p.1 : γ), (p.2 : β))) (by fun_prop)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert IsCompact.continuous_sInf (K := (univ : Set K)) isCompact_univ hf' using 2 with x
  rw [Set.domRestrict_apply, image_univ, image_eq_range]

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
