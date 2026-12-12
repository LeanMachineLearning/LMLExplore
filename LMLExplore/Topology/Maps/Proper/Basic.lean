/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Projections of closed sets along a compact set

The projection `X × Y → X` is a closed map when `Y` is compact. For a compact subset `K` of an
arbitrary space `Y`, it follows that the points `x` related by a closed relation `F ⊆ X × Y` to some
point of `K` form a closed set.

## Main statements

* `IsClosed.isClosed_setOf_exists_mem`: `{x | ∃ y ∈ K, (x, y) ∈ F}` is closed for `F` closed and `K`
  compact.

## Implementation notes

Adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/ClosedSelection.lean` in
`RemyDegenne/Clerico2026Sequential` at commit `c62c15f484dbc113a95b01a1b12ee7ddc786f87c`.
-/

public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a closed `F ⊆ X × Y` and a compact `K ⊆ Y`, the points `x` such that `(x, y) ∈ F` for some
`y ∈ K` form a closed set. -/
theorem IsClosed.isClosed_setOf_exists_mem {F : Set (X × Y)} (hF : IsClosed F) {K : Set Y}
    (hK : IsCompact K) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ F} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  convert isClosedMap_fst_of_compactSpace _
    (hF.preimage (f := fun p : X × K ↦ (p.1, (p.2 : Y))) (by fun_prop)) using 1
  ext x
  simp
