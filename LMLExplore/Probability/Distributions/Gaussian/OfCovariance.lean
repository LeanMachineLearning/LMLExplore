/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Probability.CentralLimitTheorem.Multivariate
import LMLExplore.Probability.Moments.CovarianceMatrix
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian vector with the covariances of finitely many functions

For finitely many real functions `f i` on a space with a law `Q`, `gaussianOfCov Q f` is the law on
`ι → ℝ` of the centered Gaussian vector `Z` with `cov(Z i, Z j) = cov_Q(f i, f j)`. The covariances
may be degenerate: two coordinates of `Z` are almost surely equal exactly when the difference of the
two functions is `Q`-almost surely constant.

This is the limit in the central limit theorem for the sums of the functions `f i` along independent
observations of law `Q`. For the indicators of the letters of a finite alphabet, it is the limit of
the normalized counts of the letters, with the covariance matrix `diag(q) - q qᵀ`
(`ProbabilityTheory.covariance_indicator_singleton_eq_diagonal_sub_vecMulVec`).

## Main definitions

* `ProbabilityTheory.gaussianOfCov Q f`: the law of the Gaussian vector.

## Main statements

* `ProbabilityTheory.covariance_eval_gaussianOfCov`: the covariances of the coordinates, for square
  integrable functions.
* `ProbabilityTheory.eval_ae_eq_eval_gaussianOfCov_iff`: two coordinates are almost surely equal if
  and only if the difference of the functions is almost surely constant, for square integrable
  functions.
* `ProbabilityTheory.HasLaw.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov`: the **central
  limit theorem** for finitely many square integrable functions of i.i.d. observations.

## Implementation notes

The law is Mathlib's `multivariateGaussian`, read on `ι → ℝ` instead of `EuclideanSpace ℝ ι`, like
the families of random variables of `ProbabilityTheory.HasGaussianLaw`. If a function is not square
integrable, the matrix of the covariances may fail to be positive semidefinite, and the law is then
the point mass at `0`.

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/GaussianOfCov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [Bil95] P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 29.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {ι : Type*} [Finite ι]
  {f : ι → 𝓧 → ℝ}

open Classical in
/-- The law on `ι → ℝ` of the centered Gaussian vector `Z` with the covariances
`cov(Z i, Z j) = cov_Q(f i, f j)` of finitely many functions `f i` under `Q`. -/
noncomputable def gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) : Measure (ι → ℝ) :=
  letI := Fintype.ofFinite ι
  (multivariateGaussian (0 : EuclideanSpace ℝ ι) (Matrix.of fun i j ↦ cov[f i, f j; Q])).map
    (EuclideanSpace.equiv ι ℝ)

/-- `gaussianOfCov` is the image of Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ ι`. -/
lemma gaussianOfCov_eq_map [Fintype ι] [DecidableEq ι] (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    gaussianOfCov Q f = (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (Matrix.of fun i j ↦ cov[f i, f j; Q])).map (EuclideanSpace.equiv ι ℝ) := by
  unfold gaussianOfCov
  congr!

instance isGaussian_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    IsGaussian (gaussianOfCov Q f) := by
  classical
  have := Fintype.ofFinite ι
  rw [gaussianOfCov_eq_map]
  exact isGaussian_map_equiv _

/-- `gaussianOfCov` only depends on the covariances. -/
lemma gaussianOfCov_congr {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {Q' : Measure 𝓨} {g : ι → 𝓨 → ℝ}
    (h : ∀ i j, cov[f i, f j; Q] = cov[g i, g j; Q']) :
    gaussianOfCov Q f = gaussianOfCov Q' g := by
  unfold gaussianOfCov
  simp only [h]

/-- The coordinates of a vector of law `gaussianOfCov Q f` are jointly Gaussian. -/
lemma hasGaussianLaw_id_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    HasGaussianLaw (fun z : ι → ℝ ↦ (z · )) (gaussianOfCov Q f) :=
  IsGaussian.hasGaussianLaw_id

/-- The coordinates of the Gaussian vector are centered. -/
@[simp]
lemma integral_eval_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) (i : ι) :
    ∫ z, z i ∂gaussianOfCov Q f = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [gaussianOfCov_eq_map, integral_map (f := fun z : ι → ℝ ↦ z i) (by fun_prop)
    (measurable_pi_apply i).aestronglyMeasurable]
  simp

section SquareIntegrable

variable [IsProbabilityMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q)
include hf

omit [IsProbabilityMeasure Q] in
/-- The coordinates of a vector of law `gaussianOfCov Q f` have the covariances of the functions
`f i` under `Q`, when these are square integrable. -/
lemma covariance_eval_gaussianOfCov [IsFiniteMeasure Q] (i j : ι) :
    cov[fun z ↦ z i, fun z ↦ z j; gaussianOfCov Q f] = cov[f i, f j; Q] := by
  classical
  have := Fintype.ofFinite ι
  rw [gaussianOfCov_eq_map, covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable (by fun_prop)]
  simpa using covariance_eval_multivariateGaussian (μ := 0) (posSemidef_covariance hf) i j

/-- The variance of the difference of two coordinates of the Gaussian vector is that of the
difference of the two functions. -/
lemma variance_eval_sub_eval_gaussianOfCov (i j : ι) :
    Var[fun z ↦ z i - z j; gaussianOfCov Q f] = Var[fun x ↦ f i x - f j x; Q] := by
  have h2 (i : ι) : MemLp (fun z : ι → ℝ ↦ z i) 2 (gaussianOfCov Q f) :=
    ((hasGaussianLaw_id_gaussianOfCov Q f).eval i).memLp_two
  rw [variance_fun_sub (h2 i) (h2 j), variance_fun_sub (hf i) (hf j),
    ← covariance_self (h2 i).aemeasurable, ← covariance_self (h2 j).aemeasurable,
    ← covariance_self (hf i).aemeasurable, ← covariance_self (hf j).aemeasurable]
  simp only [covariance_eval_gaussianOfCov hf]

/-- **Two coordinates of the Gaussian vector are almost surely equal** if and only if the difference
of the two functions is almost surely constant. -/
theorem eval_ae_eq_eval_gaussianOfCov_iff {i j : ι} :
    (∀ᵐ z ∂gaussianOfCov Q f, z i = z j) ↔ ∃ c, ∀ᵐ x ∂Q, f i x - f j x = c := by
  have h2 (i : ι) : MemLp (fun z : ι → ℝ ↦ z i) 2 (gaussianOfCov Q f) :=
    ((hasGaussianLaw_id_gaussianOfCov Q f).eval i).memLp_two
  have h3 := variance_eval_sub_eval_gaussianOfCov hf i j
  refine ⟨fun h ↦ ⟨_, ae_eq_integral_of_variance_eq_zero ((hf i).sub (hf j)) ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine h3.symm.trans ((variance_congr (Y := 0) ?_).trans (variance_zero _))
    exact h.mono fun z hz ↦ sub_eq_zero.2 hz
  · have h4 := ae_eq_integral_of_variance_eq_zero ((h2 i).sub (h2 j))
      (h3.trans ((variance_congr hc).trans (by simp [variance_eq_integral aemeasurable_const])))
    filter_upwards [h4] with z hz
    rw [integral_sub' ((h2 i).integrable one_le_two) ((h2 j).integrable one_le_two),
      integral_eval_gaussianOfCov, integral_eval_gaussianOfCov, sub_self] at hz
    exact sub_eq_zero.1 hz

end SquareIntegrable

/-- **The central limit theorem for finitely many functions of i.i.d. observations**: let `X k` be
independent observations of law `Q`, and `f i` finitely many functions that are square integrable
under `Q`. The normalized sums `(√n)⁻¹ * (∑ k < n, f i (X k) - n * ∫ x, f i x ∂Q)` converge in
distribution, jointly in `i`, to the Gaussian vector `Z` of law `gaussianOfCov Q f`. -/
theorem HasLaw.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → 𝓧} {Z : Ω' → ι → ℝ}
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
  have h := tendstoInDistribution_inv_sqrt_smul_sum_sub (X := fun k ↦ F ∘ X k) hW hW0 hcov hY2 hYi
    hYd
  have hc : Continuous fun v : EuclideanSpace ℝ ι ↦ fun i ↦ v i := by fun_prop
  refine (h.continuous_comp hc).congr (fun n ↦ ae_of_all _ fun ω ↦ funext fun i ↦ ?_) .rfl
  simp only [Function.comp_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, hmean, F]

end ProbabilityTheory
