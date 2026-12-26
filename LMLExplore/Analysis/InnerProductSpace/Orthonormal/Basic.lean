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
inner products. An orthogonal family of vectors of bounded norm therefore converges weakly to `0`
along the cofinite filter: its inner products with every vector tend to `0`.

Without a condition on the norms, the squared norms of the projections of a vector on the lines
spanned by the `v i` sum to at most its squared norm.

## Main statements

* `LMLExplore.sum_norm_inner_div_norm_sq_le_of_pairwise_inner_eq_zero`: for pairwise orthogonal
  vectors `v i`, `∑ i ∈ s, (‖⟪v i, x⟫‖ / ‖v i‖) ^ 2 ≤ ‖x‖ ^ 2` for every finite set `s`.
* `LMLExplore.summable_norm_inner_sq_of_pairwise_inner_eq_zero`: for pairwise orthogonal vectors
  `v i` of norm at most one, `∑ i, ‖⟪v i, x⟫‖ ^ 2` is summable.
* `LMLExplore.tendsto_inner_cofinite_zero_of_pairwise_inner_eq_zero`: for pairwise orthogonal
  vectors `v i`, all but finitely many of norm at most `C`, `⟪v i, x⟫` tends to `0` along the
  cofinite filter.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace LMLExplore

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Bessel's inequality for orthogonal families of any norms**: if the vectors `v i` are pairwise
orthogonal, then the sum of the squared norms of the projections of a vector `x` on finitely many
of the lines that they span is at most `‖x‖ ^ 2`. The norm of the projection on the line of `v i` is
`‖⟪v i, x⟫‖ / ‖v i‖`, which is `0` if `‖v i‖ = 0`. -/
theorem sum_norm_inner_div_norm_sq_le_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (x : E) (s : Finset ι) :
    ∑ i ∈ s, (‖⟪v i, x⟫_𝕜‖ / ‖v i‖) ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  -- the vectors of positive norm, normalized, are orthonormal
  let w : {i // ‖v i‖ ≠ 0} → E := fun i ↦ ((‖v i‖⁻¹ : ℝ) : 𝕜) • v i
  have hw : Orthonormal 𝕜 w := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [w, norm_smul, i.property]
    · simp only [w, inner_smul_left, inner_smul_right, hv (Subtype.coe_injective.ne hij),
        mul_zero]
  have hwx (i : {i // ‖v i‖ ≠ 0}) : ‖⟪w i, x⟫_𝕜‖ = ‖⟪v i, x⟫_𝕜‖ / ‖v i‖ := by
    simp [w, inner_smul_left, inv_mul_eq_div]
  -- the terms of the vectors of norm zero vanish
  calc ∑ i ∈ s, (‖⟪v i, x⟫_𝕜‖ / ‖v i‖) ^ 2
  _ = ∑ i ∈ s with ‖v i‖ ≠ 0, (‖⟪v i, x⟫_𝕜‖ / ‖v i‖) ^ 2 :=
    (Finset.sum_filter_of_ne fun i _ ↦ mt fun h0 ↦ by simp [h0]).symm
  _ = ∑ i ∈ s.subtype fun i ↦ ‖v i‖ ≠ 0, ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    simp only [hwx, Finset.sum_subtype_eq_sum_filter (f := fun i ↦ (‖⟪v i, x⟫_𝕜‖ / ‖v i‖) ^ 2)]
  _ ≤ ‖x‖ ^ 2 := hw.sum_inner_products_le x

/-- **Bessel's inequality for orthogonal families**: if the vectors `v i` are pairwise orthogonal
and of norm at most one, then the squared norms `‖⟪v i, x⟫‖ ^ 2` of their inner products with any
vector `x` are summable. -/
theorem summable_norm_inner_sq_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (hv1 : ∀ i, ‖v i‖ ≤ 1) (x : E) :
    Summable fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ ↦ by positivity) fun s ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (sum_norm_inner_div_norm_sq_le_of_pairwise_inner_eq_zero hv x s)
  gcongr
  -- an inner product is at most its quotient by `‖v i‖ ≤ 1`, and vanishes if `‖v i‖ = 0`
  rcases (norm_nonneg (v i)).eq_or_lt with h0 | h0
  · simpa [← h0] using norm_inner_le_norm (𝕜 := 𝕜) (v i) x
  · exact le_div_self (norm_nonneg _) h0 (hv1 i)

/-- **A bounded orthogonal family converges weakly to `0`**: if the vectors `v i` are pairwise
orthogonal and all but finitely many of them have norm at most `C`, then `⟪v i, x⟫` tends to `0`
along the cofinite filter, for every vector `x`. -/
theorem tendsto_inner_cofinite_zero_of_pairwise_inner_eq_zero {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) {C : ℝ} (hC : ∀ᶠ i in cofinite, ‖v i‖ ≤ C) (x : E) :
    Tendsto (fun i ↦ ⟪v i, x⟫_𝕜) cofinite (𝓝 0) := by
  -- Bessel's inequality for the vectors `v i / (‖v i‖ + 1)`, of norm at most one
  let w (i : ι) : E := (((‖v i‖ + 1)⁻¹ : ℝ) : 𝕜) • v i
  have hw : Pairwise fun i j ↦ ⟪w i, w j⟫_𝕜 = 0 := fun i j hij ↦ by
    simp only [w, inner_smul_left, inner_smul_right, hv hij, mul_zero]
  have hw1 (i : ι) : ‖w i‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hinner (i : ι) : ‖⟪v i, x⟫_𝕜‖ = (‖v i‖ + 1) * ‖⟪w i, x⟫_𝕜‖ := by
    have h : ⟪w i, x⟫_𝕜 = (((‖v i‖ + 1)⁻¹ : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜 := by
      rw [inner_smul_left, RCLike.conj_ofReal]
    rw [h, norm_mul, RCLike.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  have h0 := (summable_norm_inner_sq_of_pairwise_inner_eq_zero hw hw1 x).tendsto_cofinite_zero.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h0
  refine squeeze_zero_norm' (hC.mono fun i hi ↦ ?_) (by simpa using h0.const_mul (C + 1))
  rw [hinner]
  gcongr

end LMLExplore
