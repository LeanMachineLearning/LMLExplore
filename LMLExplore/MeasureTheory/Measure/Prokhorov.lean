/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness of the probability measures carried by a compact set

On a Hausdorff space with its Borel σ-algebra, the probability measures carried by a compact set
form a compact set for the topology of convergence in distribution. This is the special case of
Mathlib's Prokhorov theorem, `isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`,
in which one compact set carries all the mass, and the analogue for probability measures of
Mathlib's `isCompact_setOfPred_finiteMeasure_le_of_isCompact`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.isCompact_setOfPred_ae_mem`: the probability measures carried
  by a compact set form a compact set.

## Implementation notes

The statement generalizes the lemma `isCompact_unitIntervalLaws` of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research` from `[0, 1]` to any compact set of a Hausdorff space, with another
proof.
-/

public section

open Filter

namespace MeasureTheory.ProbabilityMeasure

/-- The probability measures carried by a compact set `K` of a Hausdorff space, with its Borel
σ-algebra, form a compact set for the topology of convergence in distribution. -/
theorem isCompact_setOfPred_ae_mem {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [BorelSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact {P : ProbabilityMeasure E | ∀ᵐ x ∂(P : Measure E), x ∈ K} := by
  convert isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := 0)
    (K := fun _ ↦ K) tendsto_const_nhds (fun _ ↦ hK) (.inr monotone_const) using 3 with P
  simp [ae_iff, null_iff_toMeasure_null, ← Set.compl_def]

end MeasureTheory.ProbabilityMeasure
