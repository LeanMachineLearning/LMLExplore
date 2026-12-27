/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Fejér kernel of the real line

The square of a cardinal sine is an integral of cardinal sines: this is the formula of the Fejér
kernel `(T * sinc (T * x / 2)) ^ 2` of the real line as an integral of the Dirichlet kernels
`2 * r * sinc (r * x)`.

## Main statements

* `Real.sinc_two_mul`: `sinc (2 * x) = sinc x * cos x`.
* `Real.integral_two_mul_mul_sinc_mul`:
  `∫ r in 0..T, 2 * r * sinc (r * x) = (T * sinc (T * x / 2)) ^ 2`.
-/

public section

namespace Real

/-- The double-angle formula for the cardinal sine. -/
lemma sinc_two_mul (x : ℝ) : sinc (2 * x) = sinc x * cos x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [sinc_of_ne_zero (by positivity), sinc_of_ne_zero hx, sin_two_mul]
  field_simp

/-- The **Fejér kernel** of the real line is the integral of the Dirichlet kernels
`2 * r * sinc (r * x)` for `r` between `0` and `T`. -/
lemma integral_two_mul_mul_sinc_mul (x T : ℝ) :
    ∫ r in 0..T, 2 * r * sinc (r * x) = (T * sinc (T * x / 2)) ^ 2 := by
  have h (r : ℝ) : HasDerivAt (fun r ↦ (r * sinc (x / 2 * r)) ^ 2) (2 * r * sinc (r * x)) r := by
    convert (hasDerivAt_mul_sinc_mul (x / 2) r).fun_pow 2 using 1
    rw [show r * x = 2 * (x / 2 * r) by ring, sinc_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring_nf

end Real
