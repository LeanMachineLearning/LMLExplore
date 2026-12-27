/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weakly compact sets of probability measures

A set of probability measures can be seen in the space `MeasureTheory.ProbabilityMeasure Ω` or in
the space `MeasureTheory.FiniteMeasure Ω`, each with its topology of weak convergence. It is compact
in one if and only if it is compact in the other.

## Main statements

* `MeasureTheory.isCompact_setOf_finiteMeasure_iff`: for a set `S` of probability measures,
  `{P : FiniteMeasure Ω | (P : Measure Ω) ∈ S}` is compact if and only if
  `{P : ProbabilityMeasure Ω | (P : Measure Ω) ∈ S}` is.
-/

public section

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  {S : Set (Measure Ω)}

/-- A set `S` of probability measures is weakly compact as a set of finite measures if and only if
it is weakly compact as a set of probability measures. -/
theorem isCompact_setOf_finiteMeasure_iff (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    IsCompact {P : FiniteMeasure Ω | (P : Measure Ω) ∈ S} ↔
      IsCompact {P : ProbabilityMeasure Ω | (P : Measure Ω) ∈ S} := by
  have h : {P : FiniteMeasure Ω | (P : Measure Ω) ∈ S} =
      ProbabilityMeasure.toFiniteMeasure '' {P | (P : Measure Ω) ∈ S} := by
    refine Set.Subset.antisymm (fun P hP ↦ ⟨⟨P, hS _ hP⟩, hP, rfl⟩) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact hP
  rw [h, ← (ProbabilityMeasure.toFiniteMeasure_isEmbedding Ω).isCompact_iff]

end MeasureTheory
