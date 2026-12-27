/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Continuous linear functionals on inner product spaces

A continuous linear functional `y` on a finite-dimensional inner product space is determined by
its values on an orthonormal basis `b`: `y = ∑ i, y (b i) • ⟪b i, ·⟫`. This is the continuous
version of `Basis.sum_dual_apply_smul_coord`, whose coordinate functionals are, for an orthonormal
basis, the inner products `⟪b i, ·⟫`. It is the identity behind unbiased estimates of a loss
functional from its values in the directions of a basis.

On a real inner product space, complete or not, the norm is smooth away from `0`, so a unit vector
`e` has a unique norming functional: a functional `q` of norm at most `1` with `q e = 1` is the
inner product `⟪e, ·⟫`. For instance, if `x` is a nearest point of the closure of a set `V` to a
point `z` outside this closure, a subgradient of the distance to `V` at `z` within the whole space
has norm at most `1` and takes the value `‖z - x‖` at `z - x`
(`HasSubgradientWithinAt.apply_sub_eq_norm_of_infDist_eq`), so it is the inner product
`⟪(z - x) / ‖z - x‖, ·⟫` with the unit vector from `x` to `z`.

A continuous linear functional on a finite product of Hilbert spaces is a sum of inner products with
fixed vectors, one for each factor. This is the Fréchet–Riesz representation for the product with
its supremum norm, which is not an inner product space.

A set contained in the finite-dimensional span of a set `s` of vectors is bounded as soon as each
functional `⟪·, v⟫`, for `v ∈ s`, is bounded on it.

The linear functions `x ↦ ⟪a, x⟫` form a subspace of the real functions on `E`, isomorphic to `E`
when `E` is finite-dimensional. They are the compensators of the complete classes of the
two-sided sub-ψ nulls.

## Main definitions

* `LMLExplore.innerFunctions E`: the linear functions `x ↦ ⟪a, x⟫` on `E`, a subspace of `E → ℝ`.
* `LMLExplore.innerEquiv`: for a finite-dimensional `E`, the continuous linear isomorphism
  `a ↦ (x ↦ ⟪a, x⟫)` of `E` onto `innerFunctions E`.

## Main statements

* `OrthonormalBasis.sum_apply_smul_innerSL`: `∑ i, y (b i) • innerSL 𝕜 (b i) = y`.
* `ContinuousLinearMap.eq_innerSL_of_norm_le_one`: a functional of norm at most `1` taking the
  value `1` at a unit vector `e` is `innerSL ℝ e`.
* `ContinuousLinearMap.exists_forall_eq_sum_inner`: a functional on a finite product of Hilbert
  spaces is `x ↦ ∑ i, ⟪v i, x i⟫` for some vectors `v i`.
* `LMLExplore.isBounded_of_forall_exists_abs_inner_le`: a set in the finite-dimensional span of `s`
  on which the inner products with the vectors of `s` are bounded is bounded.
* `LMLExplore.continuous_of_mem_innerFunctions`: the members of `innerFunctions E` are continuous.
* `LMLExplore.innerFunctions_real`: on the line, `innerFunctions ℝ` is the span `ℝ ∙ id` of the
  identity.

## Implementation notes

`ContinuousLinearMap.exists_forall_eq_sum_inner` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace OrthonormalBasis

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A continuous linear functional is the sum of its values on an orthonormal basis times the
corresponding coordinate functionals: `y = ∑ i, y (b i) • ⟪b i, ·⟫`. -/
lemma sum_apply_smul_innerSL (b : OrthonormalBasis ι 𝕜 E) (y : E →L[𝕜] 𝕜) :
    ∑ i, y (b i) • innerSL 𝕜 (b i) = y := by
  ext v
  have h := congr($(b.toBasis.sum_dual_apply_smul_coord (y : E →ₗ[𝕜] 𝕜)) v)
  simpa [OrthonormalBasis.repr_apply_apply] using h

end OrthonormalBasis

open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Uniqueness of norming functionals** in a real inner product space: a continuous linear
functional `q` of norm at most `1` that takes the value `1` at a unit vector `e` is the inner
product `⟪e, ·⟫`. -/
theorem eq_innerSL_of_norm_le_one {q : E →L[ℝ] ℝ} {e : E} (hq : ‖q‖ ≤ 1) (he : ‖e‖ = 1)
    (hqe : q e = 1) : q = innerSL ℝ e := by
  ext v
  -- Decompose `v` along `e` and its orthogonal complement, and show that `q` vanishes on `w`.
  set w := v - ⟪e, v⟫ • e with hw_def
  have hew : ⟪e, w⟫ = 0 := by
    rw [hw_def, ← Submodule.starProjection_unit_singleton ℝ he v]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self e)
      (Submodule.sub_starProjection_mem_orthogonal v)
  -- `1 + t q w = q (e + t w) ≤ ‖e + t w‖ ≤ (1 + ‖e + t w‖ ^ 2) / 2 = 1 + t ^ 2 ‖w‖ ^ 2 / 2`.
  have key (t : ℝ) : t * q w ≤ t ^ 2 * ‖w‖ ^ 2 / 2 := by
    have h₁ : q (e + t • w) ≤ ‖e + t • w‖ :=
      (le_abs_self _).trans ((q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hq))
    have h₂ : ‖e + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
      have hetw : ⟪e, t • w⟫ = 0 := by rw [real_inner_smul_right, hew, mul_zero]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hetw]
      simp [← sq, norm_smul, mul_pow, he]
    rw [map_add, map_smul, hqe, smul_eq_mul] at h₁
    nlinarith [sq_nonneg (‖e + t • w‖ - 1)]
  have hqw : q w = 0 := by
    -- Take `t = q w / s` with `s = ‖w‖ ^ 2 + 1`: then `2 s (q w) ^ 2 ≤ (q w) ^ 2 ‖w‖ ^ 2`.
    set s := ‖w‖ ^ 2 + 1 with hs
    have hpos : 0 < s := by positivity
    have h := mul_le_mul_of_nonneg_left (key (q w / s)) (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
    have e₁ : 2 * s ^ 2 * (q w / s * q w) = 2 * s * q w ^ 2 := by field_simp
    have e₂ : 2 * s ^ 2 * ((q w / s) ^ 2 * ‖w‖ ^ 2 / 2) = q w ^ 2 * ‖w‖ ^ 2 := by field_simp
    rw [e₁, e₂, hs] at h
    nlinarith [sq_nonneg (q w), mul_nonneg (sq_nonneg (q w)) (sq_nonneg ‖w‖)]
  have hv : v = w + ⟪e, v⟫ • e := by rw [hw_def, sub_add_cancel]
  rw [hv]
  simp [hqw, hqe, inner_add_right, inner_smul_right, hew, he]

/-- A continuous linear functional on a finite product of Hilbert spaces is a sum of inner products
with fixed vectors. -/
theorem exists_forall_eq_sum_inner {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (L : (∀ i, E i) →L[𝕜] 𝕜) :
    ∃ v : ∀ i, E i, ∀ x, L x = ∑ i, inner 𝕜 (v i) (x i) := by
  classical
  refine ⟨fun i ↦ (InnerProductSpace.toDual 𝕜 (E i)).symm (L.comp (.single 𝕜 E i)), fun x ↦ ?_⟩
  simp only [InnerProductSpace.toDual_symm_apply, sum_comp_single]

end ContinuousLinearMap

namespace LMLExplore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `A` be a set contained in the span of a set `s` of vectors of a real inner product space,
with a finite-dimensional span. If the inner products with each `v ∈ s` are bounded on `A`, then `A`
is bounded. -/
theorem isBounded_of_forall_exists_abs_inner_le {A s : Set E}
    [FiniteDimensional ℝ (Submodule.span ℝ s)] (hA : A ⊆ Submodule.span ℝ s)
    (h : ∀ v ∈ s, ∃ C, ∀ l ∈ A, |⟪l, v⟫| ≤ C) : Bornology.IsBounded A := by
  -- the inner products with each vector of the span are bounded on `A`
  have hspan (v : E) (hv : v ∈ Submodule.span ℝ s) : ∃ C, ∀ l ∈ A, |⟪l, v⟫| ≤ C := by
    induction hv using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨C, hC⟩ := hv
      obtain ⟨C', hC'⟩ := hw
      refine ⟨C + C', fun l hl ↦ ?_⟩
      rw [inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add (hC l hl) (hC' l hl))
    | smul a v _ hv =>
      obtain ⟨C, hC⟩ := hv
      refine ⟨|a| * C, fun l hl ↦ ?_⟩
      rw [real_inner_smul_right, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC l hl) (abs_nonneg a)
  -- expand the points of `A` in an orthonormal basis of the span
  set b := stdOrthonormalBasis ℝ (Submodule.span ℝ s)
  choose C hC using fun i ↦ hspan (b i) (b i).property
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i, C i, fun l hl ↦ ?_⟩
  calc ‖l‖ = ‖(⟨l, hA hl⟩ : Submodule.span ℝ s)‖ := Submodule.norm_coe ⟨l, hA hl⟩
    _ = ‖∑ i, ⟪b i, ⟨l, hA hl⟩⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖⟪b i, ⟨l, hA hl⟩⟫ • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, b.norm_eq_one, mul_one, real_inner_comm, Real.norm_eq_abs, Submodule.coe_inner]
      exact hC i l hl

variable (E) in
/-- The linear functions `x ↦ ⟪a, x⟫`, `a ∈ E`, on a real inner product space `E`, as a subspace
of the real functions on `E`. -/
noncomputable def innerFunctions : Submodule ℝ (E → ℝ) :=
  LinearMap.range (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ innerₗ E)

/-- The linear map whose range is `innerFunctions E` sends `a` to `x ↦ ⟪a, x⟫`. -/
private lemma ltoFun_comp_innerₗ_apply (a : E) :
    (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ innerₗ E) a = fun x ↦ ⟪a, x⟫ := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.ltoFun_apply, innerₗ_apply_apply]

/-- Membership in the linear functions `x ↦ ⟪a, x⟫`. -/
theorem mem_innerFunctions_iff {ℓ : E → ℝ} :
    ℓ ∈ innerFunctions E ↔ ∃ a, (fun x ↦ ⟪a, x⟫) = ℓ := by
  simp only [innerFunctions, LinearMap.mem_range, ltoFun_comp_innerₗ_apply]

/-- The linear functions `x ↦ ⟪a, x⟫` are continuous. -/
theorem continuous_of_mem_innerFunctions {ℓ : E → ℝ} (hℓ : ℓ ∈ innerFunctions E) :
    Continuous ℓ := by
  obtain ⟨a, rfl⟩ := mem_innerFunctions_iff.1 hℓ
  fun_prop

/-- On the line, the linear functions `x ↦ ⟪a, x⟫` are the multiples of the identity. -/
theorem innerFunctions_real : innerFunctions ℝ = ℝ ∙ (id : ℝ → ℝ) := by
  ext ℓ
  simp only [mem_innerFunctions_iff, Submodule.mem_span_singleton, funext_iff, Real.inner_apply,
    Pi.smul_apply, id_eq, smul_eq_mul]

/-- The map `a ↦ (x ↦ ⟪a, x⟫)` is injective. -/
private lemma injective_ltoFun_comp_innerₗ :
    Function.Injective (LinearMap.ltoFun ℝ E ℝ ℝ ∘ₗ innerₗ E) :=
  fun a b h ↦ ext_inner_right ℝ fun v ↦ by
    simpa only [ltoFun_comp_innerₗ_apply] using congrFun h v

/-- For a finite-dimensional `E`, the continuous linear isomorphism `a ↦ (x ↦ ⟪a, x⟫)` of `E`
onto the linear functions. -/
noncomputable def innerEquiv [FiniteDimensional ℝ E] : E ≃L[ℝ] innerFunctions E :=
  (LinearEquiv.ofInjective _ injective_ltoFun_comp_innerₗ).toContinuousLinearEquiv

@[simp]
theorem coe_innerEquiv_apply [FiniteDimensional ℝ E] (a : E) :
    ((innerEquiv a : innerFunctions E) : E → ℝ) = fun x ↦ ⟪a, x⟫ := by
  -- `innerEquiv` is `LinearEquiv.ofInjective` on the range `innerFunctions E`, made continuous
  exact (LinearEquiv.ofInjective_apply (h := injective_ltoFun_comp_innerₗ) _ a).trans
    (ltoFun_comp_innerₗ_apply a)

end LMLExplore
