/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected components that are open intervals

A complement to `Mathlib/Topology/Order/IntermediateValue.lean`, which shows that the intervals of
a densely ordered conditionally complete linear order are preconnected: the bounded open interval
`Ioo a b` is a connected component of a set exactly when the set contains the interval and neither
of its end points.

## Main statements

* `LMLExplore.connectedComponentIn_eq_Ioo_iff`: for `x ∈ Ioo a b`, the connected component of `x`
  in `U` is `Ioo a b` if and only if `Ioo a b ⊆ U`, `a ∉ U` and `b ∉ U`.

## Implementation notes

Adapted from the proof of `isLossGap_iff_exists_connectedComponentIn` in
`EValuesResearch/Results/PostHocAdmissibility/Defs.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.
-/

public section

open Set

namespace LMLExplore

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] {U : Set α} {a b x : α}

/-- In a densely ordered conditionally complete linear order with the order topology, the
connected component in `U` of a point `x` of `Ioo a b` is `Ioo a b` if and only if `U` contains
`Ioo a b` and neither `a` nor `b`. -/
theorem connectedComponentIn_eq_Ioo_iff (hx : x ∈ Ioo a b) :
    connectedComponentIn U x = Ioo a b ↔ Ioo a b ⊆ U ∧ a ∉ U ∧ b ∉ U := by
  have hab : a < b := hx.1.trans hx.2
  refine ⟨fun h ↦ ?_, fun ⟨hU, ha, hb⟩ ↦ ?_⟩
  · have hU : Ioo a b ⊆ U := h ▸ connectedComponentIn_subset U x
    -- an end point in `U` would be in the component, which is the open interval
    refine ⟨hU, fun ha ↦ ?_, fun hb ↦ ?_⟩
    · have hsub : Ico a b ⊆ Ioo a b := h ▸ isPreconnected_Ico.subset_connectedComponentIn
        (Ioo_subset_Ico_self hx) (insert_left_Ioo hab ▸ insert_subset ha hU)
      exact lt_irrefl a (hsub (left_mem_Ico.2 hab)).1
    · have hsub : Ioc a b ⊆ Ioo a b := h ▸ isPreconnected_Ioc.subset_connectedComponentIn
        (Ioo_subset_Ioc_self hx) (insert_right_Ioo hab ▸ insert_subset hb hU)
      exact lt_irrefl b (hsub (right_mem_Ioc.2 hab)).2
  · refine Subset.antisymm (fun y hy ↦ ?_) (isPreconnected_Ioo.subset_connectedComponentIn hx hU)
    have hord : (connectedComponentIn U x).OrdConnected :=
      isPreconnected_connectedComponentIn.ordConnected
    have hxC : x ∈ connectedComponentIn U x := mem_connectedComponentIn (hU hx)
    refine ⟨lt_of_not_ge fun hya ↦ ha ?_, lt_of_not_ge fun hby ↦ hb ?_⟩
    · exact connectedComponentIn_subset U x (hord.out hy hxC ⟨hya, hx.1.le⟩)
    · exact connectedComponentIn_subset U x (hord.out hxC hy ⟨hx.2.le, hby⟩)

end LMLExplore
