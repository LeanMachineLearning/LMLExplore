/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
import LMLExplore.Geometry.Euclidean.Angle.Unoriented.Basic
import TauCeti.Topology.Circle.Metric

/-!
# Arcs of the unit circle of the complex plane

The arc of center `w` and half-angle `r ≤ π` is the set of the unit complex numbers at an angle at
most `r` from the unit complex number `w`. Its ends are `w * exp (r * I)` and `w * exp (-(r * I))`,
the points at the angle `r`.

Let `W` map each unit complex number `x` to a maximizer of `⟪x, ·⟫` among the values of `W` on the
unit circle. For a unit vector `v` out of the arc and a point `u` in the arc, `⟪v, W u⟫` is at most
the larger of the values `⟪v, W x⟫` at the two ends `x`. When `W u` is the parameter of a law of a
null and `v` the direction of a sum of observations, this compares the likelihoods of the laws of an
arc to those of the laws of its two ends [EVR26, e-values atlas].

The `K`-th roots of unity cut the circle in `K` short arcs: each unit complex number is at distance
at most `π / K` from one of them. Two points with the same nearest root are then at distance at most
`2 * π / K`.

## Main statements

* `Complex.norm_eq_and_angle_eq_iff`: the points at a given angle and with a given norm.
* `Complex.inner_le_max_inner_mul_exp`: from the outside of an arc, one of its ends is at least as
  good as a given point of the arc.
* `Complex.exists_pow_eq_one_norm_sub_le`: a root of unity near a point of the circle.

## Implementation notes

`Complex.inner_le_max_inner_mul_exp` is adapted from
`EValuesResearch/Results/Atlas/ShrinkingArcs/ArcGeometry.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the arc is at most a half circle, and
`Complex.exists_pow_eq_one_norm_sub_le` from `EValuesResearch/Results/Atlas/CurveInference.lean`,
where the statement is a partition of the circle in `K` sets of diameter at most `2 * π / K`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open InnerProductGeometry Set
open scoped Real RealInnerProductSpace

namespace Complex

variable {u v w x : ℂ} {r : ℝ}

/-- **The points at a given angle.** For `w ≠ 0` and `0 ≤ r ≤ π`, the complex numbers with the
norm of `w` and at the angle `r` from `w` are `w * exp (r * I)` and `w * exp (-(r * I))`. -/
theorem norm_eq_and_angle_eq_iff (hw : w ≠ 0) (hr : r ∈ Icc 0 π) :
    ‖x‖ = ‖w‖ ∧ angle w x = r ↔ x = w * exp (r * I) ∨ x = w * exp (-(r * I)) := by
  have hexp (t : ℝ) (ht : |t| = r) : ‖w * exp (t * I)‖ = ‖w‖ ∧ angle w (w * exp (t * I)) = r := by
    refine ⟨by simp [norm_exp_ofReal_mul_I], ?_⟩
    have h : angle 1 (exp (t * I)) = Real.arccos (Real.cos t) := by
      simp [angle, Complex.inner, norm_exp_ofReal_mul_I, exp_ofReal_mul_I_re]
    rw [← angle_mul_left hw 1, mul_one] at h
    rw [h, ← Real.cos_abs, ht, Real.arccos_cos hr.1 hr.2]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have hx : x ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne (norm_ne_zero_iff.2 hw))
    have h3 : x = w * exp ((x / w).arg * I) := by
      have h := norm_mul_exp_arg_mul_I (x / w)
      rw [norm_div, h1, div_self (norm_ne_zero_iff.2 hw), ofReal_one, one_mul] at h
      rw [h, mul_div_cancel₀ x hw]
    rw [angle_comm, angle_eq_abs_arg hx hw] at h2
    rcases abs_choice (x / w).arg with h | h
    · exact .inl (by rwa [← h2, h])
    · exact .inr (by rwa [← h2, h, ofReal_neg, neg_mul, neg_neg])
  · rintro (rfl | rfl)
    · exact hexp r (abs_of_nonneg hr.1)
    · simpa using hexp (-r) (by simpa using abs_of_nonneg hr.1)

/-- **From the outside of an arc, the best point is an end.** Let `W : ℂ → ℂ` be such that
`⟪x, W y⟫ ≤ ⟪x, W x⟫` for all unit complex numbers `x` and `y`. Let `u`, `v` and `w` be unit complex
numbers and `r` a number between the angles of `w` with `u` and with `v`. Then `⟪v, W u⟫` is at most
the larger of the values `⟪v, W x⟫` at the ends `x = w * exp (r * I)` and `x = w * exp (-(r * I))`
of the arc of center `w` and half-angle `r`. -/
theorem inner_le_max_inner_mul_exp {W : ℂ → ℂ}
    (hW : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, W y⟫ ≤ ⟪x, W x⟫) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hr : r ∈ Icc (angle w u) (angle w v)) :
    ⟪v, W u⟫ ≤ max ⟪v, W (w * exp (r * I))⟫ ⟪v, W (w * exp (-(r * I)))⟫ := by
  have hr0 : r ∈ Icc 0 π := ⟨(angle_nonneg w u).trans hr.1, hr.2.trans (angle_le_pi w v)⟩
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
  rcases eq_or_ne v (-u) with rfl | hne
  · refine le_max_of_le_left ?_
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]
    exact hW _ _ hu (by simp [hw, norm_exp_ofReal_mul_I])
  obtain ⟨x, hx, hxr, h⟩ := exists_angle_eq_and_inner_le_inner hW hu hv hne hr
  rcases (norm_eq_and_angle_eq_iff hw0 hr0).1 ⟨hx.trans hw.symm, hxr⟩ with rfl | rfl
  · exact le_max_of_le_left h
  · exact le_max_of_le_right h

/-- **A root of unity near a point of the circle.** For `K ≠ 0`, every unit complex number is at
distance at most `π / K` from a `K`-th root of unity. -/
theorem exists_pow_eq_one_norm_sub_le {K : ℕ} (hK : K ≠ 0) (hu : ‖u‖ = 1) :
    ∃ z : ℂ, z ^ K = 1 ∧ ‖u - z‖ ≤ π / K := by
  -- the root of argument `2 * π * j / K`, where `j` is the integer nearest to `K * arg u / (2 * π)`
  set j : ℤ := round (u.arg * K / (2 * π))
  have h1 : |u.arg - 2 * π * j / K| ≤ π / K := by
    have h : u.arg - 2 * π * j / K = (u.arg * K / (2 * π) - j) * (2 * π / K) := by field_simp
    rw [h, abs_mul, abs_of_nonneg (a := 2 * π / K) (by positivity)]
    calc |u.arg * K / (2 * π) - j| * (2 * π / K) ≤ 1 / 2 * (2 * π / K) := by
          gcongr
          exact abs_sub_round _
      _ = π / K := by ring
  refine ⟨exp ((2 * π * j / K : ℝ) * I), ?_, ?_⟩
  · rw [← exp_natCast_mul, exp_eq_one_iff]
    refine ⟨j, ?_⟩
    push_cast
    field_simp
  · have h2 : u = exp (u.arg * I) := by simpa [hu] using (norm_mul_exp_arg_mul_I u).symm
    have h3 := (TauCeti.lipschitzWith_one_circleExp.dist_le_mul u.arg (2 * π * j / K)).trans_eq
      (one_mul _)
    rw [Circle.dist_eq_norm_coe_sub, Circle.coe_exp, Circle.coe_exp, ← h2] at h3
    exact h3.trans h1

end Complex
