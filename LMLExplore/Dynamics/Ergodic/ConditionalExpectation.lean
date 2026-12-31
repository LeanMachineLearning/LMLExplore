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

* `PreErgodic.condLExp_invariants_ae_eq_laverage`: for functions with values in `ℝ≥0∞`, of finite or
  infinite integral.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ] {T : α → α}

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
