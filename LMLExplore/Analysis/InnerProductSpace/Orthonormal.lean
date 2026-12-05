/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Bessel's inequality for orthogonal families

Mathlib's Bessel inequality (`Orthonormal.inner_products_summable`) asks for an orthonormal
family. An orthogonal family `v` of vectors of norm at most one has square-summable inner
products with every vector as well: the vectors of positive norm, once normalized, are
orthonormal, the inner products with the other vectors vanish, and normalizing only enlarges the
inner products.

## Main statements

* `LMLExplore.summable_norm_inner_sq_of_pairwise_inner_eq_zero`: for pairwise orthogonal vectors
  `v i` of norm at most one, `∑ i, ‖⟪v i, x⟫‖ ^ 2` is summable.
-/

public section

open scoped InnerProductSpace

namespace LMLExplore

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Bessel's inequality for orthogonal families**: if the vectors `v i` are pairwise orthogonal
and of norm at most one, then the squared norms `‖⟪v i, x⟫‖ ^ 2` of their inner products with any
vector `x` are summable. -/
theorem summable_norm_inner_sq_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (hv1 : ∀ i, ‖v i‖ ≤ 1) (x : E) :
    Summable fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  -- the vectors of positive norm, normalized, are orthonormal
  let K : Set ι := Function.support fun i ↦ ‖v i‖
  have hK0 (i : K) : ‖v i‖ ≠ 0 := Function.mem_support.1 i.property
  let w : K → E := fun i ↦ ((‖v i‖⁻¹ : ℝ) : 𝕜) • v i
  have hw : Orthonormal 𝕜 w := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ (hK0 i)]
    · simp only [w, inner_smul_left, inner_smul_right, hv (Subtype.coe_injective.ne hij),
        mul_zero]
  have hK : Summable fun i : K ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
    refine (hw.inner_products_summable x).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    have h : ‖⟪v i, x⟫_𝕜‖ = ‖v i‖ * ‖⟪w i, x⟫_𝕜‖ := by
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_inv, abs_norm,
        mul_inv_cancel_left₀ (hK0 i)]
    rw [h, mul_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hv1 i))
  -- the inner products with the vectors of norm zero vanish
  refine ((summable_subtype_iff_indicator (f := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2)).1 hK).congr
    fun i ↦ ?_
  by_cases hi : i ∈ K
  · exact Set.indicator_of_mem hi _
  · have h := norm_inner_le_norm (𝕜 := 𝕜) (v i) x
    rw [Function.notMem_support.1 hi, zero_mul] at h
    rw [Set.indicator_of_notMem hi, le_antisymm h (norm_nonneg _)]
    simp

end LMLExplore
