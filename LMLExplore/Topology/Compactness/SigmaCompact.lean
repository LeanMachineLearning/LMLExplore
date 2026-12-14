/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Open sets of σ-compact metrizable spaces

An open subset of a pseudometrizable space is a countable union of closed sets, so it is σ-compact
when the space is.

## Main statements

* `IsOpen.isSigmaCompact`: the open subsets of a σ-compact pseudometrizable space are σ-compact.

## Implementation notes

Adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/ClosedSelection.lean` in
`RemyDegenne/Clerico2026Sequential` at commit `c62c15f484dbc113a95b01a1b12ee7ddc786f87c`.
-/

public section

open Set

/-- An open subset of a σ-compact pseudometrizable space is σ-compact. -/
theorem IsOpen.isSigmaCompact {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] {U : Set X} (hU : IsOpen U) :
    IsSigmaCompact U := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨C, hC, -, rfl, -⟩ := hU.exists_iUnion_isClosed
  exact isSigmaCompact_iUnion C fun n ↦
    isSigmaCompact_univ.of_isClosed_subset (hC n) (subset_univ _)
