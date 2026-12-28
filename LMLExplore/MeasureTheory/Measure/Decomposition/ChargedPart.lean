/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The part of a measure charged by another one

For measures `μ` and `ν` and a level `c`, the charged part of `ν` is the restriction of `ν` to the
set on which the density `dμ/dν` is larger than `c`. It is below `ν`, and it is also below
`c⁻¹ • μ`. So the charged parts of the members of a family of measures `ν`, for a fixed `μ` and a
fixed level `c ≠ 0`, are all dominated by one multiple of `μ`, while the measures `ν` themselves
need not have a common dominating measure.

## Main definitions

* `MeasureTheory.Measure.chargedPart ν μ c`: the restriction of `ν` to `{c < dμ/dν}`.

## Main statements

* `MeasureTheory.Measure.chargedPart_le_self`: the charged part is below `ν`.
* `MeasureTheory.Measure.chargedPart_le_smul`: the charged part is below `c⁻¹ • μ`.
* `MeasureTheory.Measure.chargedPart_absolutelyContinuous`: the charged part is absolutely
  continuous with respect to `μ`.
* `MeasureTheory.Measure.chargedPart_anti`: the charged part decreases when the level increases.

## Implementation notes

The definition and the two bounds are adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Truncation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the level is a real number.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {c c' : ℝ≥0∞}

/-- The part of `ν` charged by `μ` at the level `c`: the restriction of `ν` to the set on which the
density of `μ` with respect to `ν` is larger than `c`. -/
noncomputable def chargedPart (ν μ : Measure Ω) (c : ℝ≥0∞) : Measure Ω :=
  ν.restrict {x | c < μ.rnDeriv ν x}

/-- The charged part is the restriction of `ν` to the set on which the density is larger than the
level. -/
theorem chargedPart_def (ν μ : Measure Ω) (c : ℝ≥0∞) :
    chargedPart ν μ c = ν.restrict {x | c < μ.rnDeriv ν x} :=
  (rfl)

/-- The set on which the density is larger than a level is measurable. -/
theorem measurableSet_lt_rnDeriv (μ ν : Measure Ω) (c : ℝ≥0∞) :
    MeasurableSet {x | c < μ.rnDeriv ν x} :=
  measurableSet_lt measurable_const (measurable_rnDeriv μ ν)

/-- The charged part of a finite measure is finite. -/
instance [IsFiniteMeasure ν] : IsFiniteMeasure (chargedPart ν μ c) := by
  rw [chargedPart_def]
  infer_instance

/-- The charged part of `ν` is below `ν`. -/
theorem chargedPart_le_self (ν μ : Measure Ω) (c : ℝ≥0∞) : chargedPart ν μ c ≤ ν :=
  restrict_le_self

/-- The charged part decreases when the level increases. -/
@[gcongr]
theorem chargedPart_anti (h : c ≤ c') : chargedPart ν μ c' ≤ chargedPart ν μ c :=
  restrict_mono (fun _ hx ↦ h.trans_lt hx) le_rfl

/-- The charged part of `ν` at the level `c` is below `c⁻¹ • μ`. -/
theorem chargedPart_le_smul (ν μ : Measure Ω) (c : ℝ≥0∞) : chargedPart ν μ c ≤ c⁻¹ • μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hD := measurableSet_lt_rnDeriv μ ν c
  have h1 : ∀ x ∈ {x | c < μ.rnDeriv ν x}, 1 ≤ c⁻¹ * μ.rnDeriv ν x := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    rcases eq_or_ne c 0 with rfl | hc
    · simp [ENNReal.top_mul hx.ne']
    · rw [← ENNReal.inv_mul_cancel hc hx.ne_top]
      gcongr
  rw [chargedPart_def, restrict_apply hs, inter_comm, ← restrict_apply hD, smul_apply, smul_eq_mul]
  calc ν.restrict s {x | c < μ.rnDeriv ν x}
  _ ≤ ∫⁻ x in s, c⁻¹ * μ.rnDeriv ν x ∂ν := meas_le_lintegral₀ (by fun_prop) h1
  _ = c⁻¹ * ∫⁻ x in s, μ.rnDeriv ν x ∂ν := lintegral_const_mul _ (measurable_rnDeriv μ ν)
  _ ≤ c⁻¹ * μ s := by
    gcongr
    exact setLIntegral_rnDeriv_le s

/-- The charged part of `ν` is absolutely continuous with respect to `μ`. -/
theorem chargedPart_absolutelyContinuous (ν μ : Measure Ω) (c : ℝ≥0∞) : chargedPart ν μ c ≪ μ :=
  (chargedPart_le_smul ν μ c).absolutelyContinuous.trans smul_absolutelyContinuous

end MeasureTheory.Measure
