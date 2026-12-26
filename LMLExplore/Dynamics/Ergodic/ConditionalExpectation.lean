/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Dynamics.Ergodic.Function

/-!
# Conditional expectation given the invariant sets of an ergodic map

For a map `T` that is ergodic for a finite measure `μ`, the conditional expectation given the
σ-algebra of the invariant sets (`MeasurableSpace.invariants T`) is almost everywhere the constant
`⨍ x, f x ∂μ`, and so `∫ x, f x ∂μ` for a probability measure. The statements hold for Mathlib's
`PreErgodic`, which does not ask that `T` preserve `μ`: the measurable invariant sets are null or of
null complement.

## Main statements

* `PreErgodic.condExp_invariants_ae_eq_average`: for functions with values in a Banach space.
* `PreErgodic.condLExp_invariants_ae_eq_laverage`: for functions with values in `ℝ≥0∞`, of finite or
  infinite integral.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}

/-- If every measurable set invariant under `T` is null or of null complement for the finite
measure `μ`, the conditional expectation of `f` given the invariant sets is almost everywhere the
average of `f`. -/
theorem PreErgodic.condExp_invariants_ae_eq_average [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hT : PreErgodic T μ) (f : α → E) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ⨍ y, f y ∂μ := by
  have hle := MeasurableSpace.invariants_le T
  have hm : StronglyMeasurable[MeasurableSpace.invariants T] μ[f | MeasurableSpace.invariants T] :=
    stronglyMeasurable_condExp
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [EventuallyEq]
  -- The conditional expectation is almost everywhere constant.
  borelize E
  have := hm.isSeparable_range.secondCountableTopology
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet
    (ae_of_all μ (Set.mem_range_self (f := μ[f | MeasurableSpace.invariants T]))) fun U hU ↦
      have hs := MeasurableSpace.measurableSet_invariants.1 (hm.measurable hU)
      hT.ae_mem_or_ae_notMem hs.1.nullMeasurableSet hs.2.eventuallyEqSet
  -- The constant is the average of `f`.
  have hfc : ⨍ y, f y ∂μ = c := by
    rw [average_eq, ← integral_condExp hle, ← average_eq, average_congr hc]
    exact average_const μ c
  rwa [hfc]

/-- If every measurable set invariant under `T` is null or of null complement for the finite
measure `μ`, the conditional Lebesgue expectation given the invariant sets of a function with values
in `ℝ≥0∞` is almost everywhere its average. -/
theorem PreErgodic.condLExp_invariants_ae_eq_laverage (hT : PreErgodic T μ) (f : α → ℝ≥0∞) :
    μ⁻[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ⨍⁻ y, f y ∂μ := by
  have hle := MeasurableSpace.invariants_le T
  have hm : Measurable[MeasurableSpace.invariants T] μ⁻[f | MeasurableSpace.invariants T] :=
    measurable_condLExp _ _ _
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [EventuallyEq]
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp (hm.mono hle le_rfl)
    (MeasurableSpace.comp_eq_of_measurable_invariants hm)
  have hfc : ⨍⁻ y, f y ∂μ = c := by
    rw [laverage_eq, ← lintegral_condLExp hle, ← laverage_eq, laverage_congr hc]
    exact laverage_const μ c
  rwa [hfc]
