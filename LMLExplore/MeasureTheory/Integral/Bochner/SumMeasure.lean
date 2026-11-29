/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The integral on a countable space as a series

On a countable space with measurable singletons, the integral of an integrable function `f` is the
sum of the series `∑ x, μ.real {x} • f x`, in the sense of `HasSum`: the finite sums over the
finite sets converge to the integral. This is the `HasSum` form of Mathlib's
`MeasureTheory.integral_countable`.

## Main statements

* `MeasureTheory.hasSum_integral_countable`: the series `∑ x, μ.real {x} • f x` has sum
  `∫ x, f x ∂μ`.

## Implementation notes

The statement is adapted from the helper `hasSum_mul_measureReal_singleton` of
`EValuesResearch/Results/CountableAlphabetRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, stated there for bounded functions and finite measures, and
generalized here to every integrable function, with a proof from Mathlib's
`MeasureTheory.hasSum_integral_measure`.
-/

public section

namespace MeasureTheory

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure X} {f : X → E}

/-- On a countable space with measurable singletons, the integral of an integrable function `f` is
the sum of the series `∑ x, μ.real {x} • f x`. -/
theorem hasSum_integral_countable [Countable X] [MeasurableSingletonClass X]
    (hf : Integrable f μ) : HasSum (fun x ↦ μ.real {x} • f x) (∫ x, f x ∂μ) := by
  rw [← Measure.sum_smul_dirac μ] at hf
  have h := hasSum_integral_measure hf
  rw [Measure.sum_smul_dirac μ] at h
  simpa [integral_smul_measure, integral_dirac, measureReal_def] using h

end MeasureTheory
