/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections on orthogonal complements

The orthogonal projection on `(K ⊔ L)ᗮ` can be computed in two steps: project on `Kᗮ`, then project
the result on the orthogonal complement of the image of `L` by the first projection. For a line `L`,
this adds one vector to a family and gives the projection on the orthogonal complement of its span
by a projection on the orthogonal complement of one vector.

## Main statements

* `Submodule.starProjection_orthogonal_sup`: the projection on `(K ⊔ L)ᗮ` in two steps.
* `Submodule.starProjection_orthogonal_span_insert`: the case of the span of a set and of one more
  vector.
* `Submodule.starProjection_orthogonal_singleton`: the projection on the orthogonal complement of a
  vector.
* `Submodule.norm_add_smul_sq_eq_norm_sq_starProjection_orthogonal_add`: the squared norm of
  `v + t • b`, from the projection of `v` on the orthogonal complement of `b`.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and stated here for any subspaces and over `ℝ`
or `ℂ`.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- **Projection on the orthogonal complement of a sum of subspaces**: project on `Kᗮ`, then project
on the orthogonal complement of the image of `L` by the first projection. -/
theorem starProjection_orthogonal_sup (K L : Submodule 𝕜 E) [Kᗮ.HasOrthogonalProjection]
    [(K ⊔ L)ᗮ.HasOrthogonalProjection]
    [(L.map (Kᗮ.starProjection : E →ₗ[𝕜] E))ᗮ.HasOrthogonalProjection] (z : E) :
    (K ⊔ L)ᗮ.starProjection z =
      (L.map (Kᗮ.starProjection : E →ₗ[𝕜] E))ᗮ.starProjection (Kᗮ.starProjection z) := by
  set M := L.map (Kᗮ.starProjection : E →ₗ[𝕜] E) with hM
  set R := Mᗮ.starProjection (Kᗮ.starProjection z) with hR
  have hMK : M ≤ Kᗮ := by
    rintro _ ⟨l, -, rfl⟩
    exact starProjection_apply_mem _ _
  -- on the vectors of `Kᗮ`, being orthogonal to `L` is being orthogonal to `M`
  have hLM {w : E} (hw : w ∈ Kᗮ) (l : E) : ⟪Kᗮ.starProjection l, w⟫ = ⟪l, w⟫ := by
    rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hw]
  have hRK : R ∈ Kᗮ := by
    have h := orthogonal_le (orthogonal_le hMK)
      (sub_starProjection_mem_orthogonal (K := Mᗮ) (Kᗮ.starProjection z))
    simpa using sub_mem (starProjection_apply_mem Kᗮ z) (orthogonal_le K.le_orthogonal_orthogonal h)
  refine eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← inf_orthogonal, mem_inf]
    refine ⟨hRK, (mem_orthogonal _ _).2 fun l hl ↦ ?_⟩
    rw [← hLM hRK]
    exact inner_right_of_mem_orthogonal (mem_map_of_mem hl) (starProjection_apply_mem Mᗮ _)
  · rw [← inf_orthogonal, mem_inf] at hw
    have hwM : w ∈ Mᗮ := by
      rw [mem_orthogonal]
      rintro _ ⟨l, hl, rfl⟩
      exact (hLM hw.1 l).trans (inner_right_of_mem_orthogonal hl hw.2)
    rw [← sub_add_sub_cancel z (Kᗮ.starProjection z) R, inner_add_left,
      starProjection_inner_eq_zero z w hw.1, starProjection_inner_eq_zero _ w hwM, add_zero]

/-- The projection on the orthogonal complement of the span of a set `s` and of a vector `c`, as the
projection on the orthogonal complement of the span of `s`, followed by the projection on the
orthogonal complement of the image of `c` by the first projection. -/
theorem starProjection_orthogonal_span_insert (c : E) (s : Set E)
    [(span 𝕜 s)ᗮ.HasOrthogonalProjection] [(span 𝕜 (insert c s))ᗮ.HasOrthogonalProjection]
    (z : E) :
    (span 𝕜 (insert c s))ᗮ.starProjection z =
      (𝕜 ∙ (span 𝕜 s)ᗮ.starProjection c)ᗮ.starProjection ((span 𝕜 s)ᗮ.starProjection z) := by
  have hL : (𝕜 ∙ c).map ((span 𝕜 s)ᗮ.starProjection : E →ₗ[𝕜] E) =
      𝕜 ∙ (span 𝕜 s)ᗮ.starProjection c := by
    rw [map_span, Set.image_singleton, ContinuousLinearMap.coe_coe]
  have h : span 𝕜 (insert c s) = span 𝕜 s ⊔ 𝕜 ∙ c := by rw [span_insert, sup_comm]
  have : (span 𝕜 s ⊔ 𝕜 ∙ c)ᗮ.HasOrthogonalProjection := h ▸ inferInstance
  have : ((𝕜 ∙ c).map ((span 𝕜 s)ᗮ.starProjection : E →ₗ[𝕜] E))ᗮ.HasOrthogonalProjection :=
    hL ▸ inferInstance
  simp only [h, starProjection_orthogonal_sup, hL]

/-- The projection on the orthogonal complement of a vector. -/
theorem starProjection_orthogonal_singleton (b z : E) :
    (𝕜 ∙ b)ᗮ.starProjection z = z - (⟪b, z⟫ / ((‖b‖ ^ 2 : ℝ) : 𝕜)) • b := by
  rw [starProjection_orthogonal_val, starProjection_singleton]

/-- The squared norm of `v + t • b`, from the projection of `v` on the orthogonal complement of `b`.
-/
theorem norm_add_smul_sq_eq_norm_sq_starProjection_orthogonal_add (b v : E) (t : 𝕜) :
    ‖v + t • b‖ ^ 2 =
      ‖(𝕜 ∙ b)ᗮ.starProjection v‖ ^ 2 +
        ‖t + ⟪b, v⟫ / ((‖b‖ ^ 2 : ℝ) : 𝕜)‖ ^ 2 * ‖b‖ ^ 2 := by
  have h1 : v + t • b =
      (𝕜 ∙ b)ᗮ.starProjection v + (t + ⟪b, v⟫ / ((‖b‖ ^ 2 : ℝ) : 𝕜)) • b := by
    rw [starProjection_orthogonal_singleton]
    module
  have h2 : ⟪(𝕜 ∙ b)ᗮ.starProjection v, b⟫ = 0 :=
    mem_orthogonal_singleton_iff_inner_left.1 (starProjection_apply_mem _ _)
  rw [h1, norm_add_sq (𝕜 := 𝕜), inner_smul_right, h2, norm_smul, mul_pow]
  simp

end Submodule
