/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.OfCovariance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
import LMLExplore.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Probability.Moments.Covariance.Bilin
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The central limit theorem for random vectors

For independent, identically distributed and square integrable random vectors `X k` of a
finite-dimensional real inner product space, `(√n)⁻¹ • (∑ k < n, X k - n • 𝔼[X 0])` converges in
distribution to the centered Gaussian law with the covariance of `X 0`. The covariance may be
degenerate, and then the limit is carried by a proper subspace.

For finitely many square integrable real functions `f i` of independent observations of law `Q`, the
normalized sums converge in distribution, jointly in `i`, to the Gaussian vector of law
`ProbabilityTheory.gaussianOfCov Q f`, with the covariances of the functions.

## Main statements

* `ProbabilityTheory.HasGaussianLaw.tendstoInDistribution_inv_sqrt_smul_sum_sub`: the **central
  limit theorem** in a finite-dimensional real inner product space, for any centered Gaussian limit
  `Z` with the covariance of `X 0`. Such a `Z` exists by
  `ProbabilityTheory.exists_isGaussian_covarianceBilin_eq`.
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`: the theorem
  in `EuclideanSpace ℝ ι`, with the limit law given by the covariance matrix of `X 0`.
* `ProbabilityTheory.HasLaw.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov`: the theorem
  for finitely many square integrable functions of i.i.d. observations.

## Implementation notes

The proof uses Mathlib's theorem on the line
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) and the Cramér–Wold theorem
(`tendstoInDistribution_iff_tendstoInDistribution_inner`).

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/CentralLimitTheorem/Multivariate.lean` and, for the
functions of i.i.d. observations,
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/GaussianOfCov.lean` in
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
theorem HasGaussianLaw.tendstoInDistribution_inv_sqrt_smul_sum_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E} (hZ : HasGaussianLaw Z P') (hZ0 : P'[Z] = 0)
    (hcov : covarianceBilin (P'.map Z) = covarianceBilin (P.map (X 0))) (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • P[X 0])) atTop Z
      (fun _ ↦ P) P' := by
  have hXm (k : ℕ) : AEMeasurable (X k) P := (hident k).aemeasurable_fst
  refine MeasureTheory.TendstoInDistribution.of_inner hZ.aemeasurable (fun n ↦ ?_) fun t ↦ ?_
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
  rw [hcov]
  refine IsGaussian.hasGaussianLaw_id.tendstoInDistribution_inv_sqrt_smul_sum_sub (by simp) ?_ hX
    hindep hident
  rw [Measure.map_id, covarianceBilin_multivariateGaussian_covMatrix 0 hX']

/-- **The central limit theorem for finitely many functions of i.i.d. observations**: let `X k` be
independent observations of law `Q`, and `f i` finitely many functions that are square integrable
under `Q`. The normalized sums `(√n)⁻¹ * (∑ k < n, f i (X k) - n * ∫ x, f i x ∂Q)` converge in
distribution, jointly in `i`, to the Gaussian vector `Z` of law `gaussianOfCov Q f`. -/
theorem HasLaw.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov {𝓧 : Type*}
    {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {ι : Type*} [Finite ι] {f : ι → 𝓧 → ℝ}
    {X : ℕ → Ω → 𝓧} {Z : Ω' → ι → ℝ}
    (hZ : HasLaw Z (gaussianOfCov Q f) P') (hX : ∀ k, HasLaw (X k) Q P) (hindep : iIndepFun X P)
    (hf : ∀ i, MemLp (f i) 2 Q) :
    TendstoInDistribution
      (fun (n : ℕ) ω i ↦ (√n)⁻¹ * (∑ k ∈ Finset.range n, f i (X k ω) - n * ∫ x, f i x ∂Q)) atTop Z
      (fun _ ↦ P) P' := by
  classical
  have := Fintype.ofFinite ι
  have : IsProbabilityMeasure Q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  -- the vectors of the functions and of the limit, in the Euclidean space
  let F : 𝓧 → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 fun i ↦ f i x
  let W : Ω' → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ Z ω i
  have hF : MemLp F 2 Q := memLp_piLp_iff.2 hf
  have hFm : AEMeasurable F Q := hF.aestronglyMeasurable.aemeasurable
  have hY2 : MemLp (F ∘ X 0) 2 P := (hX 0).memLp_comp hF
  have hYi : iIndepFun (fun k ↦ F ∘ X k) P :=
    hindep.comp₀ (fun _ ↦ F) (fun k ↦ (hX k).aemeasurable) fun k ↦ by rwa [(hX k).map_eq]
  have hYd (k : ℕ) : IdentDistrib (F ∘ X k) (F ∘ X 0) P P :=
    (HasLaw.comp ⟨hFm, rfl⟩ (hX k)).identDistrib (HasLaw.comp ⟨hFm, rfl⟩ (hX 0))
  have hZg : HasGaussianLaw (fun ω ↦ (Z ω ·)) P' := hZ.hasGaussianLaw
  have hW : HasGaussianLaw W P' := hZg.toLp_pi 2
  have hW0 : P'[W] = 0 := by
    ext i
    rw [eval_integral_piLp fun i ↦ (hZg.eval i).integrable]
    exact (hZ.integral_comp (measurable_pi_apply i).aestronglyMeasurable).trans
      (integral_eval_gaussianOfCov Q f i)
  have hcov : covarianceBilin (P'.map W) = covarianceBilin (P.map (F ∘ X 0)) := by
    ext x y
    refine (covarianceBilin_apply_pi (fun i ↦ (hZg.eval i).memLp_two) x y).trans
      (Eq.trans ?_ (covarianceBilin_apply_pi (fun i ↦ (hX 0).memLp_comp (hf i)) x y).symm)
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hX 0).covariance_comp (hf i).aestronglyMeasurable.aemeasurable
        (hf j).aestronglyMeasurable.aemeasurable, ← covariance_eval_gaussianOfCov hf,
      ← hZ.covariance_fun_comp (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable]
  have hmean (i : ι) : (∫ ω, F (X 0 ω) ∂P) i = ∫ x, f i x ∂Q := by
    rw [eval_integral_piLp fun i ↦ (hX 0).integrable_comp ((hf i).integrable one_le_two)]
    exact (hX 0).integral_comp (hf i).aestronglyMeasurable
  have h := hW.tendstoInDistribution_inv_sqrt_smul_sum_sub (X := fun k ↦ F ∘ X k) hW0 hcov hY2 hYi
    hYd
  have hc : Continuous fun v : EuclideanSpace ℝ ι ↦ fun i ↦ v i := by fun_prop
  refine (h.continuous_comp hc).congr (fun n ↦ ae_of_all _ fun ω ↦ funext fun i ↦ ?_) .rfl
  simp only [Function.comp_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, hmean, F]

end ProbabilityTheory
