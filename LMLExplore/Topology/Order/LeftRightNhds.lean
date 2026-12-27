/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Properties that hold on small intervals to the right of a point

A complement to `Mathlib/Topology/Order/LeftRightNhds.lean`.

## Main statements

* `Filter.eventually_nhdsGT_forall_mem_Ioc_iff`: a property holds on `(a, x]` for all `x > a` close
  to `a` if and only if it holds at all `x > a` close to `a`.
-/

public section

open Set Topology

namespace Filter

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]

/-- A property holds on `(a, x]` for all `x > a` close to `a` if and only if it holds at all `x > a`
close to `a`. -/
theorem eventually_nhdsGT_forall_mem_Ioc_iff {a : α} {p : α → Prop} :
    (∀ᶠ x in 𝓝[>] a, ∀ y ∈ Ioc a x, p y) ↔ ∀ᶠ x in 𝓝[>] a, p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with x hx hax using hx x ⟨hax, le_rfl⟩
  · by_cases ha : ∃ u, a < u
    · obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv, hvp⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu).1 h
      filter_upwards [Ioo_mem_nhdsGT hv] with x hx y hy using hvp ⟨hy.1, hy.2.trans_lt hx.2⟩
    · have : Ioi a = ∅ := eq_empty_of_forall_notMem fun u hu ↦ ha ⟨u, hu⟩
      simp [this]

end Filter
