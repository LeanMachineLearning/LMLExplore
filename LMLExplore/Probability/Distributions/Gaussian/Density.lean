/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
import LMLExplore.Analysis.CStarAlgebra.Matrix
import LMLExplore.Analysis.InnerProductSpace.Positive
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Densities of Gaussian laws in finite dimension

Tau Ceti's `TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm` gives the density of
the centred isotropic Gaussian law `N(0, c² I)` on a finite-dimensional real inner product space.
This file translates it to the law `N(m, c² I)` of `c Z + m`, for a standard Gaussian vector `Z`.
It gives the densities of the Gaussian laws that the t-test mixes
(`ProbabilityTheory.tTestAlt_eq_withDensity`).

It also bounds the densities of all the Gaussian laws in a direction. Suppose that the covariance of
a Gaussian law of mean `m` on a space of dimension `d` is at least `lam > 0`: the variance of
`⟪v, ·⟫` is at least `lam * ‖v‖ ^ 2` for every `v`. Then for every vector `u` its density at `x` is
at most `(2π lam)^(-d/2) exp (-⟪u, x - m⟫² / (2 σ²))`, where `σ²` is the variance of `⟪u, ·⟫`. The
bound depends on the law only through `lam`, `⟪u, m⟫` and `σ²`. If `lam` is the smallest eigenvalue
of the covariance and `u` is a unit eigenvector for `lam`, then `σ² = lam`. For `u = 0` the bound is
`(2π lam)^(-d/2)`, since a quotient by `0` is `0`. A Gaussian law with a degenerate covariance is
carried by an affine hyperplane: see `ProbabilityTheory.not_nondegenerate_covarianceBilin_iff`.

Finally, it computes the standard Gaussian law with the weight `exp (-t ‖x‖² / 2)`, for `t > -1`:
this is a multiple of the law `N(0, (1 + t)⁻¹ I)`. The weight has mean `(1 + t)^(-d/2)`, and it
multiplies by this constant the integral of every function of the direction of `x`. These weights
appear for the Gaussian vectors in the orthogonal complement of random vectors
(`ProbabilityTheory.lintegral_exp_mul_eq_mul_lintegral_starProjection`).

## Main statements

* `LMLExplore.map_smul_add_stdGaussian_eq_withDensity_norm`: for `c ≠ 0`, the law of `c Z + m`
  has density `(2π c²)^(-d/2) exp (-‖x - m‖² / (2 c²))` with respect to the volume, where `d` is
  the dimension.
* `LMLExplore.multivariateGaussianPDFReal_le_of_le_eigenvalues`: the pointwise bound of the density
  of `N(m, S)` on `EuclideanSpace ℝ ι`, for a symmetric matrix `S` with eigenvalues at least
  `lam > 0`.
* `ProbabilityTheory.IsGaussian.le_withDensity_of_le_covarianceBilin`: the bound for a Gaussian law
  on a finite-dimensional real inner product space, as an inequality of measures.
* `ProbabilityTheory.withDensity_exp_neg_mul_norm_sq_stdGaussian`: the standard Gaussian law with
  the weight `exp (-t ‖x‖² / 2)`, for `t > -1`, is a multiple of a centred isotropic Gaussian law.
* `ProbabilityTheory.lintegral_exp_neg_mul_norm_sq_mul_stdGaussian`: for `t > -1`, this weight gives
  the factor `(1 + t)^(-d/2)` in the integral of a function which is invariant by the positive
  dilations.
* `ProbabilityTheory.lintegral_exp_neg_mul_norm_sq_stdGaussian`: for `t > -1`, this weight has mean
  `(1 + t)^(-d/2)`.

## Implementation notes

The bounds of the density and the weights are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/SmallestEigenvalue.lean` and
`RandomOrthogonal.lean` in `RemyDegenne/evalues_research` at commit `6db2ef6`. By
`MeasureTheory.Measure.rnDeriv_le_of_le_withDensity`, the inequality of measures gives the same
bound for the density `P.rnDeriv volume`, almost everywhere.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace LMLExplore

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The density of `N(m, c² I)`.** For a nonzero scalar `c` and `m : E`, the law of `c Z + m`,
for a standard Gaussian vector `Z`, has density `(2π c²)^(-d/2) exp (-‖x - m‖² / (2 c²))` with
respect to the volume, where `d` is the dimension of `E`. -/
theorem map_smul_add_stdGaussian_eq_withDensity_norm {c : ℝ} (hc : c ≠ 0) (m : E) :
    (stdGaussian E).map (fun z ↦ c • z + m) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        ((2 * π * c ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x - m‖ ^ 2 / (2 * c ^ 2))) := by
  have h := Measure.map_map (μ := stdGaussian E) (measurable_add_const m) (measurable_const_smul c)
  rw [Function.comp_def] at h
  rw [← h, TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm E hc,
    Measure.map_add_right_withDensity]

/-- **Bound of the density of a Gaussian law in a direction.** Let `S` be a symmetric matrix with
eigenvalues at least `lam > 0`. For every vector `u`, the density at `x` of the Gaussian law of mean
`m` and covariance `S` is at most `(2π lam)^(-d/2) exp (-⟪u, x - m⟫² / (2 ⟪u, S u⟫))`, where `d` is
the dimension. If `lam` is the smallest eigenvalue and `u` is a unit eigenvector for `lam`, then
`⟪u, S u⟫ = lam`. -/
theorem multivariateGaussianPDFReal_le_of_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {lam : ℝ} (hlam : 0 < lam)
    (hle : ∀ i, lam ≤ hS.eigenvalues i) (m u x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x ≤
      (2 * π * lam) ^ (-(Fintype.card ι : ℝ) / 2) *
        exp (-⟪u, x - m⟫ ^ 2 / (2 * ⟪u, S.toEuclideanLin u⟫)) := by
  have hS' : S.PosDef := hS.posDef_iff_eigenvalues_pos.2 fun i ↦ hlam.trans_le (hle i)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  refine mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (by positivity)
  · -- the determinant is the product of the eigenvalues
    have hdet : lam ^ Fintype.card ι ≤ S.det := by
      rw [hS.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) fun i _ ↦ hle i
    calc (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
        ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (lam ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
          gcongr ?_ * ?_
          exact rpow_le_rpow_of_nonpos (by positivity) hdet (by norm_num)
      _ = (2 * π * lam) ^ (-(Fintype.card ι : ℝ) / 2) := by
          rw [mul_rpow (by positivity) hlam.le, ← rpow_natCast_mul hlam.le]
          congr 2
          ring
  · -- the Cauchy–Schwarz inequality for the forms of `S` and `S⁻¹`, at `u` and `x - m`
    have hT := hS'.isPositive_toEuclideanCLM
    have h := hT.sq_inner_le_mul_inner_ringInverse hS'.isUnit_toEuclideanCLM u (x - m)
    have hu := hT.inner_nonneg_right u
    have hxm := hT.ringInverse.inner_nonneg_right (x - m)
    simp only [← Matrix.toEuclideanCLM_inv, Matrix.toEuclideanCLM_apply] at h hu hxm
    have hq := div_le_of_le_mul₀ hu hxm (h.trans_eq (mul_comm _ _))
    calc -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2
        ≤ -(⟪u, x - m⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫) / 2 := by gcongr
      _ = -⟪u, x - m⟫ ^ 2 / (2 * ⟪u, S.toEuclideanLin u⟫) := by ring

end LMLExplore

namespace ProbabilityTheory

/-- **Bound of a Gaussian law in a direction.** Let `P` be a Gaussian law on a real inner product
space of finite dimension `d`, with mean `m`, such that the variance of `⟪v, ·⟫` is at least
`lam * ‖v‖ ^ 2` for every `v`, for some `lam > 0`. For every vector `u`, `P` is at most the measure
with density `(2π lam)^(-d/2) exp (-⟪u, x - m⟫² / (2 σ²))` with respect to the volume, where `σ²` is
the variance of `⟪u, ·⟫`. If `lam` is the smallest eigenvalue of the covariance and `u` is a unit
eigenvector for `lam`, then `σ² = lam`. -/
theorem IsGaussian.le_withDensity_of_le_covarianceBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsGaussian P] {lam : ℝ} (hlam : 0 < lam)
    (hle : ∀ v, lam * ‖v‖ ^ 2 ≤ covarianceBilin P v v) (u : E) :
    P ≤ volume.withDensity fun x ↦ ENNReal.ofReal
      ((2 * π * lam) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-⟪u, x - ∫ y, y ∂P⟫ ^ 2 / (2 * covarianceBilin P u u))) := by
  set g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
      ((2 * π * lam) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        exp (-⟪u, x - ∫ y, y ∂P⟫ ^ 2 / (2 * covarianceBilin P u u)))
  -- Step 1: the law `Q` of the coordinates in an orthonormal basis is Gaussian, with matrix `S`
  let L := (stdOrthonormalBasis ℝ E).repr
  set Q := P.map L with hQ
  have : IsGaussian Q := isGaussian_map_equiv L.toContinuousLinearEquiv
  set S := TauCeti.covMatrix Q
  have hS : S.IsHermitian := TauCeti.isHermitian_covMatrix Q
  have hcov (v : E) : ⟪L v, S.toEuclideanLin (L v)⟫ = covarianceBilin P v v := by
    rw [← TauCeti.covarianceBilin_eq_covMatrix Q IsGaussian.memLp_two_id]
    simpa using covarianceBilin_map (μ := P) IsGaussian.memLp_two_id
      (L.toContinuousLinearEquiv : E →L[ℝ] _) (L v) (L v)
  have hmean : ∫ y, y ∂Q = L (∫ y, y ∂P) := L.toContinuousLinearEquiv.integral_id_map
  -- Step 2: the eigenvalues of `S` are at least `lam`
  have hSle (i) : lam ≤ hS.eigenvalues i := by
    have h := hle (L.symm (hS.eigenvectorBasis i))
    rw [← hcov, L.apply_symm_apply, hS.toEuclideanLin_eigenvectorBasis] at h
    simpa [real_inner_smul_right] using h
  -- Step 3: the pointwise bound for `Q`, and the image of the inequality on `E`
  have hQle : Q ≤ volume.withDensity (g ∘ L.symm) := by
    rw [TauCeti.Probability.eq_multivariateGaussian_covMatrix Q,
      TauCeti.Probability.multivariateGaussian_eq_withDensity
        (hS.posDef_iff_eigenvalues_pos.2 fun i ↦ hlam.trans_le (hSle i))]
    refine withDensity_mono (ae_of_all _ fun y ↦ ?_)
    have hy : ⟪L u, y - ∫ w, w ∂Q⟫ = ⟪u, L.symm y - ∫ w, w ∂P⟫ := by
      rw [hmean, ← L.inner_map_map, map_sub, L.apply_symm_apply]
    have h := LMLExplore.multivariateGaussianPDFReal_le_of_le_eigenvalues hS hlam hSle
      (∫ w, w ∂Q) (L u) y
    rw [hy, hcov, Fintype.card_fin] at h
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact ENNReal.ofReal_le_ofReal h
  calc P = Q.map L.symm := by
        rw [hQ, Measure.map_map (by fun_prop) (by fun_prop), L.symm_comp_self, Measure.map_id]
    _ ≤ (volume.withDensity (g ∘ L.symm)).map L.symm := Measure.map_mono hQle (by fun_prop)
    _ = volume.withDensity g := by
        rw [Measure.map_withDensity_comp (by fun_prop) (by fun_prop),
          L.symm.measurePreserving.map_eq]

/-! ### Exponential weights of the squared norm -/

section ExpNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `t > -1`, the standard Gaussian law in dimension `n` with the density `exp (-t ‖x‖² / 2)` is
`(1 + t) ^ (-n / 2)` times its image by the homothety of ratio `(1 + t) ^ (-1 / 2)`. -/
theorem withDensity_exp_neg_mul_norm_sq_stdGaussian {t : ℝ} (ht : -1 < t) :
    (stdGaussian E).withDensity (fun x ↦ ENNReal.ofReal (exp (-(t * ‖x‖ ^ 2 / 2)))) =
      ENNReal.ofReal ((1 + t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
        (stdGaussian E).map ((√(1 + t))⁻¹ • ·) := by
  have h1 : 0 < 1 + t := by linarith
  have hc : (√(1 + t))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 h1).ne'
  rw [TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm E hc,
    TauCeti.Probability.stdGaussian_eq_withDensity_norm,
    ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_smul _ (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : ((√(1 + t))⁻¹) ^ 2 = (1 + t)⁻¹ := by rw [inv_pow, sq_sqrt h1.le]
  have hpow (a : ℝ) : (1 + t) ^ a * (2 * π * (1 + t)⁻¹) ^ a = (2 * π) ^ a := by
    rw [← mul_rpow h1.le (by positivity)]
    congr 1
    field_simp
  have hexp : exp (-‖x‖ ^ 2 / (2 * (1 + t)⁻¹)) =
      exp (-‖x‖ ^ 2 / 2) * exp (-(t * ‖x‖ ^ 2 / 2)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [h2, hexp, ← hpow]
  ring

/-- For `t > -1` and a measurable function `g` which is invariant by the positive dilations, the
integral of `exp (-t ‖x‖² / 2) * g x` under the standard Gaussian law in dimension `n` is
`(1 + t) ^ (-n / 2)` times the integral of `g`. -/
theorem lintegral_exp_neg_mul_norm_sq_mul_stdGaussian {t : ℝ} (ht : -1 < t) {g : E → ℝ≥0∞}
    (hg : Measurable g) (hg' : ∀ r : ℝ, 0 < r → ∀ x, g (r • x) = g x) :
    ∫⁻ x, ENNReal.ofReal (exp (-(t * ‖x‖ ^ 2 / 2))) * g x ∂stdGaussian E =
      ENNReal.ofReal ((1 + t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * ∫⁻ x, g x ∂stdGaussian E := by
  have hc : 0 < (√(1 + t))⁻¹ := inv_pos.2 (sqrt_pos.2 (by linarith))
  have h1 := lintegral_withDensity_eq_lintegral_mul (stdGaussian E)
    (f := fun x ↦ ENNReal.ofReal (exp (-(t * ‖x‖ ^ 2 / 2)))) (by fun_prop) hg
  simp only [Pi.mul_apply] at h1
  rw [← h1, withDensity_exp_neg_mul_norm_sq_stdGaussian ht, lintegral_smul_measure,
    lintegral_map hg (by fun_prop), smul_eq_mul]
  simp only [hg' _ hc]

/-- For `t > -1`, the weight `exp (-t ‖x‖² / 2)` has mean `(1 + t) ^ (-n / 2)` under the standard
Gaussian law in dimension `n`. -/
theorem lintegral_exp_neg_mul_norm_sq_stdGaussian {t : ℝ} (ht : -1 < t) :
    ∫⁻ x, ENNReal.ofReal (exp (-(t * ‖x‖ ^ 2 / 2))) ∂stdGaussian E =
      ENNReal.ofReal ((1 + t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by
  simpa using lintegral_exp_neg_mul_norm_sq_mul_stdGaussian (E := E) ht (g := 1) measurable_const
    (by simp)

end ExpNormSq

end ProbabilityTheory
