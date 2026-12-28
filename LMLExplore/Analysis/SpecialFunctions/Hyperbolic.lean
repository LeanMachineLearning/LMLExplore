/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Bounds on the exponential from hyperbolic functions

For `x ≥ 0`, Tau Ceti's bound `tanh x ≤ x`, at `x / 2`, compares `exp x - 1` with the mean of the
values of the exponential at `0` and `x`: `exp x - 1 ≤ x (exp x + 1) / 2`, the inequality between
the integral of the exponential on `[0, x]` and its trapezoidal approximation.

## Main statements

* `Real.two_mul_exp_sub_one_le_mul_exp_add_one`: `2 (exp x - 1) ≤ x (exp x + 1)` for `x ≥ 0`.

## Implementation notes

The statement is adapted from `EValuesResearch/Results/DistributionBands/Chaining.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace Real

/-- For `x ≥ 0`, `2 (exp x - 1) ≤ x (exp x + 1)`. This is the inequality `tanh y ≤ y` at
`y = x / 2`. -/
theorem two_mul_exp_sub_one_le_mul_exp_add_one {x : ℝ} (hx : 0 ≤ x) :
    2 * (exp x - 1) ≤ x * (exp x + 1) := by
  have h := tanh_le_self (div_nonneg hx zero_le_two)
  rw [tanh_eq, div_le_iff₀ (by positivity)] at h
  have h1 : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, add_halves]
  have h2 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h (exp_pos (x / 2)).le
  rw [h1]
  linear_combination 2 * h3 + (2 + x) * h2

end Real
