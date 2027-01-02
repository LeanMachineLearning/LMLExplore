/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Discrete
import TauCeti.Topology.Order.CountableSup

/-!
# Infima of families of functions on a countable type

Tau Ceti's `TauCeti.exists_countable_iSup_eq_of_continuous` gives, for a family of continuous
functions on a second-countable space, with values in a complete linear order with a
second-countable topology, a countable subfamily with the same pointwise supremum. On a countable
type no continuity is needed. This file records this case, for infima.

## Main statements

* `LMLExplore.exists_countable_iInf_eq`: a countable subfamily of a family of functions on a
  countable type has the same pointwise infimum.
-/

public section

namespace LMLExplore

/-- A family of functions on a countable type, with values in a complete linear order with a closed
order and a second-countable topology, has a countable subfamily with the same pointwise
infimum. -/
theorem exists_countable_iInf_eq {X Y ι : Type*} [Countable X] [CompleteLinearOrder Y]
    [TopologicalSpace Y] [OrderClosedTopology Y] [SecondCountableTopology Y] (f : ι → X → Y) :
    ∃ s : Set ι, s.Countable ∧ ∀ x, ⨅ i : s, f i x = ⨅ i, f i x := by
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  -- a supremum in the order dual of `Y`, for the discrete topology on `X`
  obtain ⟨s, hs, h⟩ := TauCeti.exists_countable_iSup_eq_of_continuous
    (f := fun i x ↦ OrderDual.toDual (f i x)) fun i ↦ continuous_of_discreteTopology
  refine ⟨s, hs, fun x ↦ ?_⟩
  have h1 := congrArg OrderDual.ofDual (h x)
  simp only [ofDual_iSup, OrderDual.ofDual_toDual] at h1
  rw [h1, iInf_subtype]

end LMLExplore
