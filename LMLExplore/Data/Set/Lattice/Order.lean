/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Set.Lattice.Order

/-!
# Antitone functions of the intersection of a family of sets

An antitone function `v` of sets satisfies `⨆ i, v (K i) ≤ v (⋂ i, K i)`. If one of the sets `K i`
is empty, this is an equality.

## Main statements

* `Antitone.map_iInter_eq_iSup_of_eq_empty`: the equality `v (⋂ i, K i) = ⨆ i, v (K i)`, if some
  `K i` is empty.
-/

public section

open Set

/-- If one of the sets `K i` is empty, an antitone function `v` with values in a complete lattice
satisfies `v (⋂ i, K i) = ⨆ i, v (K i)`. -/
theorem Antitone.map_iInter_eq_iSup_of_eq_empty {α β : Type*} {ι : Sort*} [CompleteLattice β]
    {v : Set α → β} (hv : Antitone v) {K : ι → Set α} {i : ι} (hi : K i = ∅) :
    v (⋂ i, K i) = ⨆ i, v (K i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ hv (iInter_subset K i))
  calc v (⋂ i, K i) ≤ v (K i) := hv (by simp [hi])
    _ ≤ ⨆ i, v (K i) := le_iSup (fun i ↦ v (K i)) i
