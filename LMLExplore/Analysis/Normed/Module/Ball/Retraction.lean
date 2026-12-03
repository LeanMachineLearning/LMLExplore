/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# The radial retraction in an inner product space

In a real inner product space, the radial retraction `TauCeti.radialRetraction r`, which scales
`x` by `min 1 (r / ‖x‖)`, is the metric projection onto the closed ball of radius `r` centred at
the origin: the vector from `x` to its retraction makes an obtuse angle with the direction to
every point of the ball. Hence the retraction moves `x` closer to every point of the ball. This
is the step that keeps the iterates of projected stochastic approximation schemes, such as
projected temporal-difference learning, in a ball containing their target without increasing
their distance to it.

## Main statements

* `TauCeti.real_inner_sub_radialRetraction_sub_radialRetraction_nonpos`: for `‖y‖ ≤ r`,
  `⟪x - Π x, y - Π x⟫ ≤ 0`, with `Π = radialRetraction r`.
* `TauCeti.norm_sub_radialRetraction_le_norm_sub`: for `‖y‖ ≤ r`, `‖y - Π x‖ ≤ ‖y - x‖`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} {y : E}

/-- **The radial retraction is the metric projection onto the closed ball**: for `y` in the
closed ball of radius `r`, the vector from `x` to its radial retraction makes an obtuse angle
with the vector from the retraction to `y`: `⟪x - Π x, y - Π x⟫ ≤ 0`. -/
theorem real_inner_sub_radialRetraction_sub_radialRetraction_nonpos (hy : ‖y‖ ≤ r) (x : E) :
    ⟪x - radialRetraction r x, y - radialRetraction r x⟫_ℝ ≤ 0 := by
  rcases le_total ‖x‖ r with hx | hx
  · simp [radialRetraction_of_norm_le hx]
  rw [radialRetraction_of_le_norm hx]
  rcases (norm_nonneg x).eq_or_lt with hx0 | hx0
  · simp [norm_eq_zero.1 hx0.symm]
  have hk : r / ‖x‖ ≤ 1 := (div_le_one hx0).2 hx
  have hxy : ⟪x, y⟫_ℝ ≤ ‖x‖ * r :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
  have hsub : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by rw [sub_smul, one_smul]
  have hxx : r / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * r := by field_simp
  rw [hsub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hxx]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hk) (sub_nonpos.2 hxy)

/-- **The radial retraction moves a point closer to the closed ball**: for `y` in the closed ball
of radius `r`, `‖y - Π x‖ ≤ ‖y - x‖`, with `Π = radialRetraction r`. -/
theorem norm_sub_radialRetraction_le_norm_sub (hy : ‖y‖ ≤ r) (x : E) :
    ‖y - radialRetraction r x‖ ≤ ‖y - x‖ := by
  have h := real_inner_sub_radialRetraction_sub_radialRetraction_nonpos hy x
  have hsq : ‖y - x‖ ^ 2 = ‖y - radialRetraction r x‖ ^ 2 -
      2 * ⟪x - radialRetraction r x, y - radialRetraction r x⟫_ℝ +
        ‖x - radialRetraction r x‖ ^ 2 := by
    rw [real_inner_comm, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by nlinarith [sq_nonneg ‖x - radialRetraction r x‖])

end TauCeti
