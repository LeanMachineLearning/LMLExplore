/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import Statlib.EValues.RIPr
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The effective null of the image of a null

Let `φ` be a measurable map and `S` a null. The image by `φ` of a measure in the effective null of
`S` is in the effective null of the image `mapNull φ S`. The converse holds when `φ` generates the
σ-algebra, since every e-variable for `S` is then a function `Y ∘ φ` with `Y` an e-variable for the
image. A measurable equivalence is a particular case.

## Main statements

* `ProbabilityTheory.map_mem_effectiveSet_mapNull`: the image of a member of the effective null.
* `ProbabilityTheory.map_mem_effectiveSet_mapNull_iff_of_eq_comap`: the equivalence for a map that
  generates the σ-algebra.
* `MeasurableEquiv.map_mem_effectiveSet_mapNull_iff`: the equivalence for a measurable equivalence.

## Implementation notes

The statements and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/Map.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {φ : Ω → Ω'}
  {μ : Measure Ω} {S : Set (Measure Ω)}

/-- The image by a measurable map `φ` of a member of the effective null of `S` is in the effective
null of the image of `S` by `φ`. -/
theorem map_mem_effectiveSet_mapNull (hφ : Measurable φ) (hμ : μ ∈ effectiveSet S) :
    μ.map φ ∈ effectiveSet (mapNull φ S) := by
  refine mem_effectiveSet_iff.2 fun X hX ↦ ?_
  rw [lintegral_map hX.measurable hφ]
  exact mem_effectiveSet_iff.1 hμ _ ((isEVar_mapNull_iff hφ hX.measurable).1 hX)

/-- If `φ` generates the σ-algebra, the image of a measure `μ` by `φ` is in the effective null of
the image of `S` exactly when `μ` is in the effective null of `S`. -/
theorem map_mem_effectiveSet_mapNull_iff_of_eq_comap (hφ : mΩ = MeasurableSpace.comap φ mΩ') :
    μ.map φ ∈ effectiveSet (mapNull φ S) ↔ μ ∈ effectiveSet S := by
  have hφm : Measurable φ := measurable_iff_comap_le.2 hφ.ge
  refine ⟨fun h ↦ mem_effectiveSet_iff.2 fun X hX ↦ ?_, map_mem_effectiveSet_mapNull hφm⟩
  -- the e-variable is a function of `φ`
  have hXm : Measurable[MeasurableSpace.comap φ mΩ'] X := hX.measurable.mono hφ.le le_rfl
  obtain ⟨Y, hY, rfl⟩ := hXm.exists_eq_measurable_comp
  have h1 := mem_effectiveSet_iff.1 h Y ((isEVar_mapNull_iff hφm hY).2 hX)
  rwa [lintegral_map hY hφm] at h1

/-- The image of a measure `μ` by a measurable equivalence is in the effective null of the image of
`S` exactly when `μ` is in the effective null of `S`. -/
theorem _root_.MeasurableEquiv.map_mem_effectiveSet_mapNull_iff (e : Ω ≃ᵐ Ω') :
    μ.map e ∈ effectiveSet (mapNull e S) ↔ μ ∈ effectiveSet S :=
  map_mem_effectiveSet_mapNull_iff_of_eq_comap e.measurableEmbedding.comap_eq.symm

end ProbabilityTheory
