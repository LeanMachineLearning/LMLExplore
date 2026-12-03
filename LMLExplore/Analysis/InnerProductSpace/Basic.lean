/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Basic identities in real inner product spaces

## Main statements

* `LMLExplore.norm_sub_smul_sq_real`: the expansion
  `‖x - a • y‖² = ‖x‖² - 2 a ⟪x, y⟫ + a² ‖y‖²` of the squared distance after a step `a • y`.
-/

public section

open scoped InnerProductSpace

namespace LMLExplore

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared norm of `x - a • y` in a real inner product space:
`‖x - a • y‖² = ‖x‖² - 2 a ⟪x, y⟫ + a² ‖y‖²`. -/
theorem norm_sub_smul_sq_real (x y : F) (a : ℝ) :
    ‖x - a • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * ⟪x, y⟫_ℝ + a ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end LMLExplore
