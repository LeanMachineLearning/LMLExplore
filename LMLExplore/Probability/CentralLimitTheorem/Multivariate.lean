/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Probability.Moments.Covariance
import LMLExplore.Probability.Moments.CovarianceBilin
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The central limit theorem for random vectors

For independent, identically distributed and square integrable random vectors `X k` of a
finite-dimensional real inner product space, `(√n)⁻¹ • (∑ k < n, X k - n • 𝔼[X 0])` converges in
distribution to the centered Gaussian law with the covariance of `X 0`. The covariance may be
degenerate, and then the limit is carried by a proper subspace.

## Main statements

* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub`: the **central limit theorem** in
  a finite-dimensional real inner product space, for any centered Gaussian limit `Z` with the
  covariance of `X 0`. Such a `Z` exists by
  `ProbabilityTheory.exists_isGaussian_covarianceBilin_eq`.
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`: the theorem
  in `EuclideanSpace ℝ ι`, with the limit law given by the covariance matrix of `X 0`.

## Implementation notes

The proof uses Mathlib's theorem on the line
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) and the Cramér–Wold theorem
(`tendstoInDistribution_iff_tendstoInDistribution_inner`).

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/CentralLimitTheorem/Multivariate.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [Bil95] P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 29.
-/

public section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The central limit theorem for random vectors**: let `X k` be independent, identically
distributed and square integrable random vectors of a finite-dimensional real inner product space,
and let `Z` be a centered Gaussian vector with the covariance of `X 0`, which may be degenerate.
Then `(√n)⁻¹ • (∑ k < n, X k - n • 𝔼[X 0])` converges to `Z` in distribution. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E} (hZ : HasGaussianLaw Z P') (hZ0 : P'[Z] = 0)
    (hcov : covarianceBilin (P'.map Z) = covarianceBilin (P.map (X 0))) (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) atTop Z
      (fun _ ↦ P) P' := by
  have hXm (k : ℕ) : AEMeasurable (X k) P := (hident k).aemeasurable_fst
  refine TendstoInDistribution.of_inner hZ.aemeasurable (fun n ↦ ?_) fun t ↦ ?_
  · exact ((Finset.aemeasurable_fun_sum _ fun k _ ↦ hXm k).sub_const _).fun_const_smul _
  have hi : Measurable fun x : E ↦ ⟪x, t⟫ := by fun_prop
  have hZt0 : P'[fun ω ↦ ⟪Z ω, t⟫] = 0 := by
    simp_rw [real_inner_comm t]
    rw [integral_inner hZ.integrable, hZ0, inner_zero_right]
  have hXt0 : P[fun ω ↦ ⟪X 0 ω, t⟫] = ⟪P[X 0], t⟫ := by
    simp_rw [real_inner_comm t]
    exact integral_inner (hX.integrable one_le_two) t
  have hlaw : HasLaw (fun ω ↦ ⟪Z ω, t⟫) (gaussianReal 0 Var[fun ω ↦ ⟪X 0 ω, t⟫; P].toNNReal)
      P' := by
    have hZt : HasGaussianLaw (fun ω ↦ ⟪Z ω, t⟫) P' := by
      simpa [real_inner_comm t] using hZ.map_fun (innerSL ℝ t)
    refine ⟨hZt.aemeasurable, ?_⟩
    rw [hZt.map_eq_gaussianReal, hZt0, ← covarianceBilin_map_self hX,
      ← covarianceBilin_map_self hZ.memLp_two, hcov]
  have hXt : MemLp (fun ω ↦ ⟪X 0 ω, t⟫) 2 P := by
    simp_rw [real_inner_comm t]
    exact (innerSL ℝ t).comp_memLp' hX
  refine (tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω ↦ ⟪X k ω, t⟫) hlaw hXt
    (hindep.comp (fun _ x ↦ ⟪x, t⟫) fun _ ↦ hi) fun k ↦ (hident k).comp hi).congr
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) .rfl
  simp only [hXt0, real_inner_smul_left, inner_sub_left, sum_inner]

/-- **The central limit theorem in `ℝ^ι`**: for independent, identically distributed and square
integrable random vectors `X k` of `EuclideanSpace ℝ ι`, the law of
`(√n)⁻¹ • (∑ k < n, X k - n • 𝔼[X 0])` converges to the centered Gaussian law with the covariance
matrix of `X 0`, whose entries are the covariances of the coordinates of `X 0`. The matrix may be
singular. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) atTop id
      (fun _ ↦ P)
      (multivariateGaussian 0 (Matrix.of fun i j ↦ cov[fun ω ↦ X 0 ω i, fun ω ↦ X 0 ω j; P])) := by
  have hXm := hX.aemeasurable
  have hX' : MemLp id 2 (P.map (X 0)) := (memLp_map_measure_iff (by fun_prop) hXm).2 hX
  have hcov : (Matrix.of fun i j ↦ cov[fun ω ↦ X 0 ω i, fun ω ↦ X 0 ω j; P]) =
      TauCeti.covMatrix (P.map (X 0)) := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hXm,
      Matrix.of_apply]
  have hS := TauCeti.posSemidef_covMatrix _ hX'
  rw [hcov]
  refine tendstoInDistribution_inv_sqrt_smul_sum_sub IsGaussian.hasGaussianLaw_id (by simp) ?_ hX
    hindep hident
  ext x y
  rw [Measure.map_id, TauCeti.covarianceBilin_eq_covMatrix _ hX',
    TauCeti.covarianceBilin_eq_covMatrix _ IsGaussian.memLp_two_id,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hS]

end ProbabilityTheory
