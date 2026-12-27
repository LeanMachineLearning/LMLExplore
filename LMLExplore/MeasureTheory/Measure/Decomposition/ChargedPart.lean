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

* `MeasureTheory.Measure.chargedPart μ ν c`: the restriction of `ν` to `{c < dμ/dν}`.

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
noncomputable def chargedPart (μ ν : Measure Ω) (c : ℝ≥0∞) : Measure Ω :=
  ν.restrict {x | c < μ.rnDeriv ν x}

/-- The charged part is the restriction of `ν` to the set on which the density is larger than the
level. -/
theorem chargedPart_def (μ ν : Measure Ω) (c : ℝ≥0∞) :
    chargedPart μ ν c = ν.restrict {x | c < μ.rnDeriv ν x} :=
  (rfl)

/-- The set on which the density is larger than a level is measurable. -/
theorem measurableSet_lt_rnDeriv (μ ν : Measure Ω) (c : ℝ≥0∞) :
    MeasurableSet {x | c < μ.rnDeriv ν x} :=
  measurableSet_lt measurable_const (measurable_rnDeriv μ ν)

/-- The charged part of a finite measure is finite. -/
instance [IsFiniteMeasure ν] : IsFiniteMeasure (chargedPart μ ν c) := by
  rw [chargedPart_def]
  infer_instance

/-- The charged part of `ν` is below `ν`. -/
theorem chargedPart_le_self (μ ν : Measure Ω) (c : ℝ≥0∞) : chargedPart μ ν c ≤ ν :=
  restrict_le_self

/-- The charged part decreases when the level increases. -/
@[gcongr]
theorem chargedPart_anti (h : c ≤ c') : chargedPart μ ν c' ≤ chargedPart μ ν c :=
  restrict_mono (fun _ hx ↦ h.trans_lt hx) le_rfl

/-- The charged part of `ν` at the level `c` is below `c⁻¹ • μ`. -/
theorem chargedPart_le_smul (μ ν : Measure Ω) (c : ℝ≥0∞) : chargedPart μ ν c ≤ c⁻¹ • μ := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hD := measurableSet_lt_rnDeriv μ ν c
  rw [chargedPart_def, restrict_apply hs, smul_apply, smul_eq_mul]
  calc ν (s ∩ {x | c < μ.rnDeriv ν x})
  _ = ∫⁻ _ in s ∩ {x | c < μ.rnDeriv ν x}, 1 ∂ν := by simp
  _ ≤ ∫⁻ x in s ∩ {x | c < μ.rnDeriv ν x}, c⁻¹ * μ.rnDeriv ν x ∂ν := by
    refine setLIntegral_mono' (hs.inter hD) fun x hx ↦ ?_
    have hcx : c < μ.rnDeriv ν x := hx.2
    rcases eq_or_ne c 0 with rfl | hc
    · simp [ENNReal.top_mul hcx.ne']
    · rw [← ENNReal.inv_mul_cancel hc hcx.ne_top]
      gcongr
  _ ≤ ∫⁻ x in s, c⁻¹ * μ.rnDeriv ν x ∂ν := lintegral_mono_set inter_subset_left
  _ = c⁻¹ * ∫⁻ x in s, μ.rnDeriv ν x ∂ν := lintegral_const_mul _ (measurable_rnDeriv μ ν)
  _ ≤ c⁻¹ * μ s := by
    gcongr
    exact setLIntegral_rnDeriv_le s

/-- The charged part of `ν` is absolutely continuous with respect to `μ`. -/
theorem chargedPart_absolutelyContinuous (μ ν : Measure Ω) (c : ℝ≥0∞) : chargedPart μ ν c ≪ μ :=
  (chargedPart_le_smul μ ν c).absolutelyContinuous.trans smul_absolutelyContinuous

end MeasureTheory.Measure
