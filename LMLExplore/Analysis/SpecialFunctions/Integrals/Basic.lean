/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of `exp (c x)` over an interval

Mathlib computes the integral over `[a, b]` of `exp x`, and of `exp (c x)` for a complex number
`c ≠ 0` (`integral_exp_mul_complex`). This file has the formula for a real number `c ≠ 0`.

## Main statements

* `Real.integral_exp_mul`: `∫_a^b exp (c x) dx = (exp (c b) - exp (c a)) / c` for a real `c ≠ 0`.
-/

public section

namespace Real

/-- For a real number `c ≠ 0`, the integral of `exp (c x)` over `[a, b]` is
`(exp (c b) - exp (c a)) / c`. -/
theorem integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, exp (c * x) = (exp (c * b) - exp (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left _ hc, integral_exp, smul_eq_mul, inv_mul_eq_div]

end Real
