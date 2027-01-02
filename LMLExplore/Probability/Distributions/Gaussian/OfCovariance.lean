/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian vector with the covariances of finitely many functions

For finitely many square integrable real functions `f i` on a space with a law `Q`,
`gaussianOfCov Q f` is the law on `ι → ℝ` of the centered Gaussian vector `Z` with
`cov(Z i, Z j) = cov_Q(f i, f j)`. The covariances may be degenerate: two coordinates of `Z` are
almost surely equal exactly when the difference of the two functions is `Q`-almost surely constant.

This is the limit in the central limit theorem for the sums of the functions `f i` along independent
observations of law `Q`
(`ProbabilityTheory.HasLaw.tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianOfCov`). For the
indicators of the letters of a finite alphabet, it is the limit of the normalized counts of the
letters, with the covariance matrix `diag(q) - q qᵀ`
(`ProbabilityTheory.covariance_indicator_singleton_eq_diagonal_sub_vecMulVec`).

## Main definitions

* `ProbabilityTheory.gaussianOfCov Q f`: the law of the Gaussian vector.

## Main statements

* `ProbabilityTheory.covariance_eval_gaussianOfCov`: the covariances of the coordinates, for square
  integrable functions.
* `ProbabilityTheory.HasGaussianLaw.hasLaw_gaussianOfCov`: a centered Gaussian vector with the
  covariances of the functions has the law `gaussianOfCov Q f`.
* `ProbabilityTheory.isNegInvariant_gaussianOfCov`: the Gaussian vector is symmetric.
* `ProbabilityTheory.eval_ae_eq_eval_gaussianOfCov_iff`: two coordinates are almost surely equal if
  and only if the difference of the functions is almost surely constant, for square integrable
  functions under a probability measure.
* `ProbabilityTheory.hasLaw_mulVec_gaussianOfCov`: for square integrable functions under a finite
  measure and a matrix `a`, the image `a *ᵥ Z` is a Gaussian vector, with the covariances of the
  linear combinations `∑ i, a k i * f i` of the functions.
* `ProbabilityTheory.dotProduct_ae_eq_dotProduct_gaussianOfCov_iff`: for square integrable functions
  under a probability measure, `a ⬝ᵥ Z` and `b ⬝ᵥ Z` are almost surely equal if and only if the
  difference of `∑ i, a i * f i` and `∑ i, b i * f i` is almost surely constant.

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

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {ι : Type*} [Finite ι]
  {f : ι → 𝓧 → ℝ}

open Classical in
/-- The law on `ι → ℝ` of the centered Gaussian vector `Z` with the covariances
`cov(Z i, Z j) = cov_Q(f i, f j)` of finitely many square integrable functions `f i` under `Q`. If
the matrix of the covariances is not positive semidefinite, which can only happen when the functions
are not square integrable or `Q` is not finite, the law is the point mass at `0`. -/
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

/-- The coordinates of a vector of law `gaussianOfCov Q f` are square integrable. -/
lemma memLp_two_eval_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) (i : ι) :
    MemLp (fun z : ι → ℝ ↦ z i) 2 (gaussianOfCov Q f) :=
  ((hasGaussianLaw_id_gaussianOfCov Q f).eval i).memLp_two

/-- **Characterization of `gaussianOfCov`**: a Gaussian vector `Z` with centered coordinates and
`cov(Z i, Z j) = cov_Q(f i, f j)` for all `i` and `j` has the law `gaussianOfCov Q f`. -/
theorem HasGaussianLaw.hasLaw_gaussianOfCov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ι → ℝ} (hZ : HasGaussianLaw Z P) (h0 : ∀ i, P[fun ω ↦ Z ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = cov[f i, f j; Q]) :
    HasLaw Z (gaussianOfCov Q f) P := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨hZ.aemeasurable, ?_⟩
  -- the vector in the Euclidean space, whose law is given by its mean and its covariance matrix
  let W : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (Z ω ·)
  have hW : HasGaussianLaw W P := hZ.toLp_pi 2
  have := hW.isGaussian_map
  have hmean : ∫ x, x ∂P.map W = 0 := by
    rw [integral_map hW.aemeasurable (by fun_prop)]
    ext i
    rw [eval_integral_piLp fun i ↦ (hZ.eval i).integrable]
    exact h0 i
  have hmat : TauCeti.covMatrix (P.map W) = Matrix.of fun i j ↦ cov[f i, f j; Q] := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hW.aemeasurable,
      Matrix.of_apply, ← hcov]
  rw [gaussianOfCov_eq_map, ← hmat, ← hmean,
    ← TauCeti.Probability.eq_multivariateGaussian_covMatrix,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW.aemeasurable]
  exact congrArg P.map (funext fun ω ↦ by ext i; simp [W])

/-- The coordinates of the Gaussian vector are centered. -/
@[simp]
lemma integral_eval_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) (i : ι) :
    ∫ z, z i ∂gaussianOfCov Q f = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [gaussianOfCov_eq_map, integral_map (f := fun z : ι → ℝ ↦ z i) (by fun_prop)
    (measurable_pi_apply i).aestronglyMeasurable]
  simp

/-- The Gaussian vector is symmetric: `Z` and `-Z` have the same law. -/
instance isNegInvariant_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    (gaussianOfCov Q f).IsNegInvariant := by
  have := Fintype.ofFinite ι
  have h := hasGaussianLaw_id_gaussianOfCov Q f
  have hneg : HasGaussianLaw (fun z : ι → ℝ ↦ -z) (gaussianOfCov Q f) := h.fun_neg
  -- a vector of law `gaussianOfCov Q f` and its opposite are centered Gaussian vectors with the
  -- same covariances
  have h1 := (h.hasLaw_gaussianOfCov (Q := gaussianOfCov Q f) (f := fun i z ↦ z i)
    (integral_eval_gaussianOfCov Q f) fun _ _ ↦ rfl).map_eq
  have h2 := (hneg.hasLaw_gaussianOfCov (Q := gaussianOfCov Q f) (f := fun i z ↦ z i)
    (by simp [integral_neg]) (by simp)).map_eq
  exact ⟨h2.trans (h1.symm.trans Measure.map_id')⟩

section SquareIntegrable

variable [IsFiniteMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q)
include hf

/-- The coordinates of a vector of law `gaussianOfCov Q f` have the covariances of the functions
`f i` under `Q`, when these are square integrable. -/
lemma covariance_eval_gaussianOfCov (i j : ι) :
    cov[fun z ↦ z i, fun z ↦ z j; gaussianOfCov Q f] = cov[f i, f j; Q] := by
  classical
  have := Fintype.ofFinite ι
  rw [gaussianOfCov_eq_map, covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable (by fun_prop)]
  simpa using covariance_eval_multivariateGaussian (μ := 0) (posSemidef_covariance hf) i j

/-- For square integrable functions `f i` under a finite measure `Q`, the variance of the difference
of two coordinates of the Gaussian vector is that of the difference of the two functions. -/
lemma variance_eval_sub_eval_gaussianOfCov (i j : ι) :
    Var[fun z ↦ z i - z j; gaussianOfCov Q f] = Var[fun x ↦ f i x - f j x; Q] := by
  have h2 := memLp_two_eval_gaussianOfCov Q f
  rw [variance_fun_sub (h2 i) (h2 j), variance_fun_sub (hf i) (hf j),
    ← covariance_self (h2 i).aemeasurable, ← covariance_self (h2 j).aemeasurable,
    ← covariance_self (hf i).aemeasurable, ← covariance_self (hf j).aemeasurable]
  simp only [covariance_eval_gaussianOfCov hf]

/-- For square integrable functions `f i` under a probability measure `Q`, **two coordinates of the
Gaussian vector are almost surely equal** if and only if the difference of the two functions is
`Q`-almost surely constant. -/
theorem eval_ae_eq_eval_gaussianOfCov_iff [IsProbabilityMeasure Q] {i j : ι} :
    (∀ᵐ z ∂gaussianOfCov Q f, z i = z j) ↔ ∃ c, ∀ᵐ x ∂Q, f i x - f j x = c := by
  have h2 := memLp_two_eval_gaussianOfCov Q f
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

section LinearImages

variable {ι κ : Type*} [Fintype ι] {f : ι → 𝓧 → ℝ}

/-- The linear forms of a vector of law `gaussianOfCov Q f` have mean `0`. -/
@[simp]
lemma integral_dotProduct_gaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) (a : ι → ℝ) :
    ∫ z, a ⬝ᵥ z ∂gaussianOfCov Q f = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ ↦
    ((memLp_two_eval_gaussianOfCov Q f i).integrable one_le_two).const_mul _]
  simp [integral_const_mul]

/-- **Linear images of the Gaussian vector.** For square integrable functions `f i` under a finite
measure `Q` and a matrix `a`, if `Z` has the law `gaussianOfCov Q f`, then `a *ᵥ Z` has the law
`gaussianOfCov` of the linear combinations `x ↦ ∑ i, a k i * f i x`. -/
theorem hasLaw_mulVec_gaussianOfCov [Finite κ] [IsFiniteMeasure Q]
    (hf : ∀ i, MemLp (f i) 2 Q) (a : Matrix κ ι ℝ) :
    HasLaw (fun z ↦ a *ᵥ z) (gaussianOfCov Q fun k x ↦ a k ⬝ᵥ fun i ↦ f i x)
      (gaussianOfCov Q f) := by
  have := Fintype.ofFinite κ
  have hz := memLp_two_eval_gaussianOfCov Q f
  refine HasGaussianLaw.hasLaw_gaussianOfCov ?_ (fun k ↦ ?_) fun k l ↦ ?_
  · simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
      (hasGaussianLaw_id_gaussianOfCov Q f).map_fun (Matrix.mulVecLin a).toContinuousLinearMap
  · simp only [Matrix.mulVec_apply, integral_dotProduct_gaussianOfCov]
  · simp only [Matrix.mulVec_apply_eq_sum, dotProduct]
    rw [covariance_fun_sum_fun_sum (fun i ↦ (hz i).const_mul _) (fun i ↦ (hz i).const_mul _),
      covariance_fun_sum_fun_sum (fun i ↦ (hf i).const_mul _) (fun i ↦ (hf i).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_gaussianOfCov hf]

/-- **When two linear forms of the Gaussian vector are equal.** For square integrable functions
`f i` under a probability measure `Q`, let `Z` have the law `gaussianOfCov Q f`. Then `a ⬝ᵥ Z` and
`b ⬝ᵥ Z` are almost surely equal if and only if the difference of `x ↦ ∑ i, a i * f i x` and
`x ↦ ∑ i, b i * f i x` is `Q`-almost surely constant. -/
theorem dotProduct_ae_eq_dotProduct_gaussianOfCov_iff [IsProbabilityMeasure Q]
    (hf : ∀ i, MemLp (f i) 2 Q) {a b : ι → ℝ} :
    (∀ᵐ z ∂gaussianOfCov Q f, a ⬝ᵥ z = b ⬝ᵥ z) ↔
      ∃ c, ∀ᵐ x ∂Q, (a ⬝ᵥ fun i ↦ f i x) - (b ⬝ᵥ fun i ↦ f i x) = c := by
  have h := hasLaw_mulVec_gaussianOfCov hf (Matrix.of ![a, b])
  have hf' (k : Fin 2) : MemLp (fun x ↦ Matrix.of ![a, b] k ⬝ᵥ fun i ↦ f i x) 2 Q := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun i _ ↦ (hf i).const_mul _
  have h2 := eval_ae_eq_eval_gaussianOfCov_iff hf' (i := 0) (j := 1)
  rw [← h.map_eq, ae_map_iff h.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _)
    (measurable_pi_apply _))] at h2
  simpa only [Matrix.mulVec_apply_eq_sum, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h2

end LinearImages

end ProbabilityTheory
