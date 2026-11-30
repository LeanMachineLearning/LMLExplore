/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions

/-!
# Countable families of functions that induce a second countable topology

If the topology of a space `X` is induced by a family of functions `f · i : X → Y i`, that is, by
the map `f : X → ∀ i, Y i` to the product, and is second countable, then countably many functions
of the family induce it.

## Main statements

* `Topology.IsInducing.exists_countable_isInducing`: some countable subfamily of a family of
  functions that induces a second countable topology induces it.

## Implementation notes

The statement is adapted from the special case of the topology of convergence in distribution
(`exists_countable_forall_exists_weakBox_subset`) of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, with a proof from Mathlib's
`TopologicalSpace.exists_countable_of_generateFrom`.
-/

public section

open TopologicalSpace Topology

/-- **Countably many functions induce a second countable topology.** If the functions `f · i`
induce the topology of a second countable space `X`, then there is a countable set `s` of indices
such that the functions `f · i` with `i ∈ s` induce it. -/
theorem Topology.IsInducing.exists_countable_isInducing {X ι : Type*} {Y : ι → Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [∀ i, TopologicalSpace (Y i)]
    {f : X → ∀ i, Y i} (hf : IsInducing f) :
    ∃ s : Set ι, s.Countable ∧ IsInducing fun x (i : s) ↦ f x i := by
  -- countably many open sets of the topologies induced by the `f · i` generate the topology
  obtain ⟨S, hS, hSc, hSe⟩ := exists_countable_of_generateFrom <|
    (hf.eq_induced.trans (induced_to_pi f)).trans (generateFrom_iUnion_isOpen _).symm
  have hi (U : S) : ∃ i, IsOpen[induced (f · i) inferInstance] (U : Set X) :=
    Set.mem_iUnion.1 (hS U.property)
  choose i hi using hi
  have : Countable S := hSc.to_subtype
  refine ⟨Set.range i, Set.countable_range i, ⟨le_antisymm ?_ ?_⟩⟩
  · exact ((Pi.continuous_precomp' _).comp hf.continuous).le_induced
  · rw [induced_to_pi]
    refine (le_generateFrom fun U hU ↦ ?_).trans_eq hSe.symm
    exact iInf_le (fun j : Set.range i ↦ induced (f · j) inferInstance)
      ⟨_, Set.mem_range_self ⟨U, hU⟩⟩ U (hi ⟨U, hU⟩)
