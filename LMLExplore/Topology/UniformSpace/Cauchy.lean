/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Complete subsets of uniform spaces

## Main statements

* `IsComplete.inter_isClosed`: the intersection of a complete set and a closed set is complete.
-/

public section

/-- The intersection of a complete set and a closed set is complete. -/
theorem IsComplete.inter_isClosed {α : Type*} [UniformSpace α] {s t : Set α} (hs : IsComplete s)
    (ht : IsClosed t) : IsComplete (s ∩ t) := by
  intro f hf hfst
  obtain ⟨x, hxs, hfx⟩ := hs f hf (hfst.trans (Filter.principal_mono.2 Set.inter_subset_left))
  have := hf.1
  exact ⟨x, ⟨hxs, ht.mem_of_tendsto (f := id) hfx <|
    Filter.le_principal_iff.1 (hfst.trans (Filter.principal_mono.2 Set.inter_subset_right))⟩, hfx⟩
