/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The function `exp (-1 / x)` extended by zero

Mathlib's `expNegInvGlue` is `x ↦ exp (-x⁻¹)` for `x > 0` and `0` for `x ≤ 0`. Mathlib gives its
values on `x ≤ 0` (`expNegInvGlue.zero_of_nonpos`). This file adds its values on `x > 0`.

## Main statements

* `expNegInvGlue.eq_exp_of_pos`: `expNegInvGlue x = exp (-x⁻¹)` for `x > 0`.
-/

public section

namespace expNegInvGlue

/-- For `x > 0`, the function `expNegInvGlue` is `exp (-x⁻¹)`. -/
theorem eq_exp_of_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, hx.not_ge]

end expNegInvGlue
