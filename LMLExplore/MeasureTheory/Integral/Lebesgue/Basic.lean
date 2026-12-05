/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Products under a vanishing Lebesgue integral

A function `f : α → ℝ≥0∞` with `∫⁻ f ∂μ = 0` vanishes almost everywhere, so the integral of
`f * g` vanishes for every `g`, with no measurability of `g`. This is the degenerate case of
normalizing a density by its integral, where the normalizing constant is `0`.

## Main statements

* `MeasureTheory.lintegral_mul_eq_zero_of_lintegral_eq_zero`: if `∫⁻ f ∂μ = 0`, then
  `∫⁻ f * g ∂μ = 0`.

## Implementation notes

Adapted from `Grunwald2024Safe/ForLMLExplore/Probability/Kernel/Posterior.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `046a93988376a4016d41d3884eb620bd6a1cb1e5`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ≥0∞}

/-- If an almost everywhere measurable function `f` has integral `0`, then so has `f * g` for
every function `g`. -/
theorem lintegral_mul_eq_zero_of_lintegral_eq_zero (hf : AEMeasurable f μ)
    (hf_zero : ∫⁻ a, f a ∂μ = 0) (g : α → ℝ≥0∞) :
    ∫⁻ a, f a * g a ∂μ = 0 := by
  rw [lintegral_eq_zero_iff' hf] at hf_zero
  rw [lintegral_congr_ae (g := 0) (hf_zero.mono fun a ha ↦ by simp [ha]), lintegral_zero_fun]

end MeasureTheory
