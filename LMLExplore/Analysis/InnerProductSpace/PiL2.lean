/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean spaces: dot products and projection on the constant vectors

## Dot products

On `ι → ℝ` the default norm is the sup norm, so a bound on the Euclidean norm of a vector `u` is
naturally stated through `u ⬝ᵥ u`. This file bounds the norm of `toLp 2 u : EuclideanSpace ℝ ι`
through the dot product `u ⬝ᵥ u`, and relates the inner product with `toLp 2 u` to the dot product
with `u`. The identity `ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2` itself is Tau Ceti's
`EuclideanSpace.dotProduct_ofLp_self`.

## Constant vectors

The constant vectors of `EuclideanSpace 𝕜 ι` form a subspace `EuclideanSpace.constLine 𝕜 ι`, a line
when `ι` is nonempty. The orthogonal projection on it replaces every coordinate by the mean of the
coordinates, and its orthogonal complement is the space of the vectors whose coordinates sum to `0`.

## Main definitions

* `EuclideanSpace.constLine 𝕜 ι`: the subspace of the constant vectors of `EuclideanSpace 𝕜 ι`.

## Main statements

* `EuclideanSpace.inner_toLp_left_eq_dotProduct`: `⟪toLp 2 u, y⟫ = ofLp y ⬝ᵥ u`.
* `EuclideanSpace.norm_toLp_le_abs_of_dotProduct_le_sq`: `u ⬝ᵥ u ≤ L ^ 2` implies
  `‖toLp 2 u‖ ≤ |L|`.
* `EuclideanSpace.mem_constLine_iff`, `EuclideanSpace.mem_constLine_orthogonal_iff`: membership in
  `constLine 𝕜 ι` and in its orthogonal complement.
* `EuclideanSpace.starProjection_constLine_apply`: the coordinates of the projection on the constant
  vectors are the mean of the coordinates.
* `EuclideanSpace.norm_sq_orthogonalProjectionOnto_constLine_orthogonal`: the squared norm of the
  projection on the orthogonal complement of the constant vectors is the sum of the squared
  deviations of the coordinates from their mean.
* `EuclideanSpace.finrank_constLine`, `EuclideanSpace.finrank_constLine_orthogonal`: the constant
  vectors have dimension `1` when `ι` is nonempty, and their orthogonal complement has dimension
  `card ι - 1`.
-/

public section

open WithLp
open scoped RealInnerProductSpace

namespace EuclideanSpace

/-! ### Dot products -/

section DotProduct

variable {ι : Type*} [Fintype ι]

/-- The inner product with `toLp 2 u` is the dot product with `u`. -/
theorem inner_toLp_left_eq_dotProduct (u : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ⟪toLp 2 u, y⟫ = ofLp y ⬝ᵥ u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_trivial]

/-- A bound `u ⬝ᵥ u ≤ L ^ 2` is the bound `‖toLp 2 u‖ ≤ |L|` on the Euclidean norm. -/
theorem norm_toLp_le_abs_of_dotProduct_le_sq {u : ι → ℝ} {L : ℝ} (hu : u ⬝ᵥ u ≤ L ^ 2) :
    ‖(toLp 2 u : EuclideanSpace ℝ ι)‖ ≤ |L| := by
  rw [← abs_norm]
  exact sq_le_sq.1 (by rwa [← dotProduct_ofLp_self, ofLp_toLp])

end DotProduct

/-! ### The constant vectors -/

section ConstLine

variable (𝕜 ι : Type*) [RCLike 𝕜]

/-- The subspace of the constant vectors of `EuclideanSpace 𝕜 ι`, spanned by the vector whose
coordinates are all `1`. -/
noncomputable def constLine : Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
  𝕜 ∙ toLp 2 fun _ ↦ 1

theorem constLine_def : constLine 𝕜 ι = 𝕜 ∙ toLp 2 fun _ ↦ 1 := (rfl)

variable {𝕜 ι} in
/-- The elements of `constLine 𝕜 ι` are the vectors whose coordinates are all equal. -/
@[simp]
theorem mem_constLine_iff {x : EuclideanSpace 𝕜 ι} : x ∈ constLine 𝕜 ι ↔ ∃ c, ∀ i, x i = c := by
  simp [constLine_def, Submodule.mem_span_singleton, PiLp.ext_iff, eq_comm]

/-- For a nonempty `ι`, the constant vectors form a line. -/
@[simp]
theorem finrank_constLine [Nonempty ι] : Module.finrank 𝕜 (constLine 𝕜 ι) = 1 :=
  finrank_span_singleton fun h ↦ by simpa using congr($h (Classical.arbitrary ι))

variable [Fintype ι]

/-- The orthogonal complement of the constant vectors has dimension `card ι - 1`. -/
@[simp]
theorem finrank_constLine_orthogonal :
    Module.finrank 𝕜 (constLine 𝕜 ι)ᗮ = Fintype.card ι - 1 := by
  have h := (constLine 𝕜 ι).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at h
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Fintype.card_eq_zero] at h ⊢
    lia
  · rw [finrank_constLine] at h
    lia

variable {𝕜 ι}

/-- The orthogonal complement of the constant vectors is the space of the vectors whose coordinates
sum to `0`. -/
@[simp]
theorem mem_constLine_orthogonal_iff {x : EuclideanSpace 𝕜 ι} :
    x ∈ (constLine 𝕜 ι)ᗮ ↔ ∑ i, x i = 0 := by
  simp [constLine_def, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]

/-- The orthogonal projection on the constant vectors replaces every coordinate by the mean of the
coordinates. -/
@[simp]
theorem starProjection_constLine_apply (x : EuclideanSpace 𝕜 ι) (i : ι) :
    (constLine 𝕜 ι).starProjection x i = (∑ j, x j) / Fintype.card ι := by
  rw [constLine_def, Submodule.starProjection_singleton]
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]

/-- The orthogonal projection on the constant vectors preserves the sum of the coordinates. -/
theorem sum_starProjection_constLine (x : EuclideanSpace 𝕜 ι) :
    ∑ i, (constLine 𝕜 ι).starProjection x i = ∑ i, x i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  simp [mul_div_cancel₀]

/-- The squared norm of the projection on the orthogonal complement of the constant vectors is the
sum of the squared deviations of the coordinates from their mean. -/
theorem norm_sq_orthogonalProjectionOnto_constLine_orthogonal (x : EuclideanSpace 𝕜 ι) :
    ‖(constLine 𝕜 ι)ᗮ.orthogonalProjectionOnto x‖ ^ 2 =
      ∑ i, ‖x i - (∑ j, x j) / Fintype.card ι‖ ^ 2 := by
  rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
    Submodule.starProjection_orthogonal_val, EuclideanSpace.norm_sq_eq]
  simp

end ConstLine

end EuclideanSpace
