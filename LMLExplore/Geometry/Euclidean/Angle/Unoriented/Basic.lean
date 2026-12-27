/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Intermediate angles along a segment

Along a segment that avoids the origin, the angle with a fixed vector `w` takes every value between
its values at the two ends. Hence between a unit vector `u` in the cap of the unit vectors at an
angle at most `r` from `w` and a unit vector `v` out of this cap and not opposite to `u`, there is a
unit vector `x` on the boundary of the cap, in the plane of `u` and `v`.

This gives the parameters to keep when a cap is replaced by its boundary. Let `W` map each unit
vector `x` to a maximizer of `⟪x, ·⟫` among the values of `W` at the unit vectors. Then
`⟪v, W u⟫ ≤ ⟪v, W x⟫` for the point `x` above: from the outside of a cap, no point of the cap is
better than every point of its boundary. With `W u` the parameter of a law of a null, and `v` the
direction of a sum of observations, this compares the likelihoods of the laws of a cap to those of
its boundary [EVR26, e-values atlas].

## Main statements

* `InnerProductGeometry.exists_mem_segment_angle_eq`: the intermediate value theorem for the angle
  along a segment.
* `InnerProductGeometry.exists_angle_eq_and_inner_le_inner`: from the outside of a cap, some point
  of its boundary is at least as good as a given point of the cap.

## Implementation notes

`InnerProductGeometry.exists_angle_eq_and_inner_le_inner` is adapted from
`EValuesResearch/Results/Atlas/ShrinkingArcs/ArcGeometry.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the cap is an arc of the unit circle of the complex plane, at most a half
circle.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open NormedSpace (normalize)
open Set
open scoped RealInnerProductSpace

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v w : E} {r : ℝ}

/-- **Intermediate angles.** Along a segment that does not contain the origin, the angle with a
vector `w` takes every value between its values at the two ends. -/
theorem exists_mem_segment_angle_eq (h0 : (0 : E) ∉ segment ℝ u v)
    (hr : r ∈ Icc (angle w u) (angle w v)) : ∃ x ∈ segment ℝ u v, angle w x = r := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨u, left_mem_segment ℝ u v, le_antisymm hr.1 (hr.2.trans_eq (by simp))⟩
  refine (convex_segment u v).isPreconnected.intermediate_value (left_mem_segment ℝ u v)
    (right_mem_segment ℝ u v) (fun x hx ↦ ContinuousAt.continuousWithinAt ?_) hr
  exact ContinuousAt.comp (f := fun x : E ↦ (w, x)) (g := fun p : E × E ↦ angle p.1 p.2)
    (continuousAt_angle hw (ne_of_mem_of_not_mem hx h0)) (by fun_prop)

/-- **From the outside of a cap, the best point is on its boundary.** Let `W : E → E` be such that
`⟪x, W y⟫ ≤ ⟪x, W x⟫` for all unit vectors `x` and `y`. Let `u` and `v` be two unit vectors that are
not opposite and `r` a number between the angles of `w` with `u` and with `v`. Then some unit vector
`x` at the angle `r` from `w` has `⟪v, W u⟫ ≤ ⟪v, W x⟫`. -/
theorem exists_angle_eq_and_inner_le_inner {W : E → E}
    (hW : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, W y⟫ ≤ ⟪x, W x⟫) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ -u) (hr : r ∈ Icc (angle w u) (angle w v)) :
    ∃ x : E, ‖x‖ = 1 ∧ angle w x = r ∧ ⟪v, W u⟫ ≤ ⟪v, W x⟫ := by
  have h0 : (0 : E) ∉ segment ℝ u v := fun h ↦ hne <| by
    rw [mem_segment_iff_sameRay, zero_sub, sub_zero] at h
    exact (h.eq_of_norm_eq (by rw [norm_neg, hu, hv])).symm
  obtain ⟨y, hy, rfl⟩ := exists_mem_segment_angle_eq h0 hr
  have hy0 : y ≠ 0 := ne_of_mem_of_not_mem hy h0
  have hx := NormedSpace.norm_normalize hy0
  refine ⟨normalize y, hx, angle_normalize_right w y, ?_⟩
  -- compare the values at `u` and at the direction of `y = a • u + b • v`
  have h1 : ⟪y, W u⟫ ≤ ⟪y, W (normalize y)⟫ := by
    rw [← NormedSpace.norm_smul_normalize y, real_inner_smul_left, real_inner_smul_left,
      NormedSpace.norm_smul_normalize y]
    exact mul_le_mul_of_nonneg_left (hW _ u hx hu) (norm_nonneg y)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rcases hb.eq_or_lt with rfl | hb0
  · obtain rfl : a = 1 := by simpa using hab
    simp [NormedSpace.normalize_eq_self_of_norm_eq_one, hu]
  have h2 := mul_le_mul_of_nonneg_left (hW u _ hu hx) ha
  simp only [inner_add_left, real_inner_smul_left] at h1
  exact le_of_mul_le_mul_left (by linarith) hb0

end InnerProductGeometry
