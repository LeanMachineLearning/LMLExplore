/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Basic identities and inequalities in real inner product spaces

## Main statements

* `LMLExplore.norm_sub_smul_sq_real`: the expansion
  `‖x - a • y‖² = ‖x‖² - 2 a ⟪x, y⟫ + a² ‖y‖²` of the squared distance after a step `a • y`.
* `LMLExplore.mul_norm_sub_le_norm_smul_sub_smul`: scaling two vectors `x` and `y` of equal norms by
  factors that are at least `c` multiplies their distance by at least `c`.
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

/-- Scaling two vectors `x` and `y` of equal norms by factors `a` and `b` that are at least `c`
multiplies their distance by at least `c`. -/
theorem mul_norm_sub_le_norm_smul_sub_smul {x y : F} {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b)
    (hxy : ‖x‖ = ‖y‖) : c * ‖x - y‖ ≤ ‖a • x - b • y‖ := by
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)).trans (norm_nonneg _)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : ⟪x, y⟫_ℝ ≤ ‖y‖ ^ 2 := (real_inner_le_norm x y).trans_eq (by rw [hxy, sq])
  have h2 : c * c ≤ a * b := mul_le_mul ha hb hc (hc.trans ha)
  rw [mul_pow, norm_sub_sq_real, norm_sub_smul_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_left, hxy]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1), mul_nonneg (sq_nonneg (a - b))
    (sq_nonneg ‖y‖)]

end LMLExplore
