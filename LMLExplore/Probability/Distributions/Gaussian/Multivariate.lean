/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Standard Gaussian vectors, and Gaussian laws in finite dimension

Complements to Mathlib's `ProbabilityTheory.stdGaussian`, the standard Gaussian law on a
finite-dimensional inner product space: how to obtain it from independent real Gaussian variables,
how to obtain every Gaussian law in finite dimension from it, its covariances with the linear
forms, and the characteristic function of a finite family of independent standard Gaussian vectors.

## Main statements

* `ProbabilityTheory.covariance_innerSL_stdGaussian`: for the standard Gaussian law, the covariance
  of `⟪a, ·⟫` and of a continuous linear form `M` is `M a`.
* `ProbabilityTheory.integral_cexp_sum_inner_pi_stdGaussian`: for independent standard Gaussian
  vectors `x i`, the mean of `exp (I * ∑ i, ⟪x i, v i⟫)` is `exp (-(∑ i, ‖v i‖ ^ 2) / 2)`.
* `ProbabilityTheory.IsGaussian.exists_eq_map_stdGaussian`: every Gaussian law on a
  finite-dimensional real normed space is the image of a standard Gaussian law by a continuous
  affine map.
* `ProbabilityTheory.iIndepFun.hasLaw_toLp_standardize_stdGaussian`: for a finite family of
  independent variables `X i` of laws `𝒩(μ i, v i)` with `v i ≠ 0`, the vector of the standardized
  variables `(X i - μ i) / √(v i)` has the standard Gaussian law on `EuclideanSpace ℝ ι`.

## Implementation notes

`ProbabilityTheory.integral_cexp_sum_inner_pi_stdGaussian` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-- For the standard Gaussian law of a Euclidean space, the covariance of `⟪a, ·⟫` and of a linear
form `M` is `M a`: the vector `a` represents the covariances with `⟪a, ·⟫`. -/
theorem covariance_innerSL_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a : E) (M : StrongDual ℝ E) :
    cov[innerSL ℝ a, M; stdGaussian E] = M a := by
  have h := TauCeti.Probability.covariance_inner_stdGaussian a
    ((InnerProductSpace.toDual ℝ E).symm M)
  rw [real_inner_comm] at h
  simpa only [coe_innerSL_apply, InnerProductSpace.toDual_symm_apply] using h

/-- The characteristic function of a finite family of independent standard Gaussian vectors: the
mean of `exp (I * ∑ i, ⟪x i, v i⟫)` is `exp (-(∑ i, ‖v i‖ ^ 2) / 2)`. -/
theorem integral_cexp_sum_inner_pi_stdGaussian {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : ι → E) :
    ∫ x, Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      ((Real.exp (-(∑ i, ‖v i‖ ^ 2) / 2) : ℝ) : ℂ) := by
  have h (x : ι → E) : Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) =
      ∏ i, Complex.exp ((⟪x i, v i⟫ : ℝ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
  simp only [h]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i (y : E) ↦ Complex.exp ((⟪y, v i⟫ : ℝ) * Complex.I))]
  simp only [← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Every Gaussian law on a real normed space of finite dimension `d`, with any covariance, is the
image of the standard Gaussian law on `EuclideanSpace ℝ (Fin d)` by a continuous affine map. -/
theorem IsGaussian.exists_eq_map_stdGaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsGaussian P] :
    ∃ f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ᴬ[ℝ] E, P = (stdGaussian _).map f := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  obtain ⟨m, A, hQ⟩ : ∃ (m : _) (A : _ →L[ℝ] _), P.map e = (stdGaussian _).map fun x ↦ m + A x := by
    have h := TauCeti.Probability.eq_multivariateGaussian_covMatrix (P.map e)
    rw [multivariateGaussian] at h
    exact ⟨_, _, h⟩
  refine ⟨e.symm.toContinuousLinearMap.toContinuousAffineMap.comp
    (.const ℝ _ m + A.toContinuousAffineMap), ?_⟩
  calc P = (P.map e).map e.symm := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), e.symm_comp_self, Measure.map_id]
    _ = (stdGaussian _).map (e.symm ∘ fun x ↦ m + A x) := by
        rw [hQ, Measure.map_map (by fun_prop) (by fun_prop)]
    _ = _ := congrArg (stdGaussian _).map (funext fun x ↦ by simp)

namespace iIndepFun

/-- For a finite family of independent variables `X i` of laws `𝒩(μ i, v i)` with `v i ≠ 0`, the
vector of the standardized variables `(X i - μ i) / √(v i)` is a standard Gaussian vector. -/
theorem hasLaw_toLp_standardize_stdGaussian {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0} (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (hv : ∀ i, v i ≠ 0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ (X i ω - μ i) / √(v i))
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hZ (i : ι) : HasLaw (fun ω ↦ (X i ω - μ i) / √(v i)) (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const (gaussianReal_sub_const (hlaw i) (μ i)) √(v i)
    rwa [sub_self, zero_div, show v i / NNReal.mk (√(v i) ^ 2) (sq_nonneg _) = 1 from ?_] at h
    ext
    simp [hv i]
  have h_indep : iIndepFun (fun i ω ↦ (X i ω - μ i) / √(v i)) P :=
    hX.comp (fun i x ↦ (x - μ i) / √(v i)) fun _ ↦ by fun_prop
  rw [← map_pi_eq_stdGaussian]
  exact (HasLaw.mk (by fun_prop) rfl).fun_comp (h_indep.hasLaw_pi hZ)

end iIndepFun

end ProbabilityTheory
