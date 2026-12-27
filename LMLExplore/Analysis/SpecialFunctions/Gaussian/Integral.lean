/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrability of a power times a Gaussian function

Mathlib proves that `x ↦ x ^ r * exp (-b * x ^ 2)` is integrable on `ℝ` for `b > 0` and `r > -1`.
This file adds a linear term in the exponential, for the power `|x| ^ r` of the absolute value,
which is positive on both sides of `0`.

## Main statements

* `Real.integrable_exp_mul_sub_mul_sq_mul_abs_rpow`: for `c > 0` and `r > -1`, the function
  `s ↦ exp (a * s - c * s ^ 2) * |s| ^ r` is integrable.

## Implementation notes

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/MixtureLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Set

namespace Real

/-- The function `s ↦ exp (a s - c s²) |s| ^ r` is integrable on `ℝ` for every `a`, when `c > 0` and
`r > -1`. -/
lemma integrable_exp_mul_sub_mul_sq_mul_abs_rpow {c r : ℝ} (a : ℝ) (hc : 0 < c) (hr : -1 < r) :
    Integrable fun s ↦ exp (a * s - c * s ^ 2) * |s| ^ r := by
  have h := (TauCeti.MeasureTheory.integrable_comp_abs
    (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hc) hr)).const_mul (exp (a ^ 2 / (2 * c)))
  refine h.mono (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun s ↦ ?_)
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), mul_left_comm, ← exp_add,
    mul_comm, sq_abs]
  gcongr
  -- `a s ≤ a² / (2 c) + c s² / 2`
  have h2 : 0 ≤ (a - c * s) ^ 2 / (2 * c) := by positivity
  have h3 : (a - c * s) ^ 2 / (2 * c) = a ^ 2 / (2 * c) - a * s + c / 2 * s ^ 2 := by
    field_simp
    ring
  linarith

end Real
