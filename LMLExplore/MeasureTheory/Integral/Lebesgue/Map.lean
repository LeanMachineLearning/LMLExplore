/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Lebesgue integral of a function extended by zero along a measurable embedding

Complement to Mathlib's `Mathlib.MeasureTheory.Integral.Lebesgue.Map`.

## Main statements

* `MeasurableEmbedding.lintegral_extend_zero`: for a measurable embedding `φ`, the integral under
  `μ` of `f` extended by `0` outside the range of `φ` is the integral of `f` under `μ.comap φ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasurableEmbedding

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {φ : α → β}

/-- For a measurable embedding `φ`, a function `f` extended by `0` outside the range of `φ` has the
integral of `f` under the restriction `μ.comap φ`. -/
theorem lintegral_extend_zero (hφ : MeasurableEmbedding φ) (μ : Measure β) (f : α → ℝ≥0∞) :
    ∫⁻ y, Function.extend φ f 0 y ∂μ = ∫⁻ x, f x ∂μ.comap φ := by
  have h_supp : Function.support (Function.extend φ f 0) ⊆ range φ := fun y hy ↦ by
    by_contra h
    exact hy (Function.extend_apply' _ _ _ h)
  rw [← setLIntegral_eq_of_support_subset h_supp, ← hφ.map_comap, hφ.lintegral_map]
  simp_rw [hφ.injective.extend_apply]

end MeasurableEmbedding
