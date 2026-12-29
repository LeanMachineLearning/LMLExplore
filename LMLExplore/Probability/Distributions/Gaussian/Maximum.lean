/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The maximum of a Gaussian vector

The maximum of the coordinates of a centered Gaussian vector, whose covariance may be degenerate,
has a Gaussian law if and only if the coordinates are almost surely equal. Its mean is then `0`, and
it is positive otherwise. For two coordinates, the mean of the maximum is `s / √(2π)`, where `s²` is
the variance of their difference. The coordinates need not be centered: they have a common mean `m`,
and the mean of the maximum is compared with `m`.

The first statement follows from one that does not involve maxima: two jointly Gaussian variables
with the same mean are almost surely equal as soon as some Gaussian variable, of any mean, is almost
surely at least both.

## Main statements

* `ProbabilityTheory.HasGaussianLaw.variance_eq_of_ae_le`: two Gaussian variables `Y ≤ M` have the
  same variance.
* `ProbabilityTheory.HasGaussianLaw.variance_sub_eq_zero_of_ae_le`: the difference of two jointly
  Gaussian variables, both almost surely at most a Gaussian variable, has variance `0`.
* `ProbabilityTheory.HasGaussianLaw.ae_eq_of_ae_le`: if moreover the two variables have the same
  mean, they are almost surely equal.
* `ProbabilityTheory.HasGaussianLaw.hasGaussianLaw_iSup_iff_ae_eq`: the maximum of a Gaussian vector
  whose coordinates have the same mean is Gaussian if and only if the coordinates are almost surely
  equal.
* `ProbabilityTheory.HasGaussianLaw.lt_integral_iSup_iff_not_hasGaussianLaw`: the mean of the
  maximum of a nonempty Gaussian vector whose coordinates have mean `m` is larger than `m` if and
  only if the maximum is not Gaussian.
* `ProbabilityTheory.HasGaussianLaw.integral_max`: the mean of the maximum of two jointly Gaussian
  variables of mean `m` is `m + s / √(2π)`, where `s²` is the variance of their difference.
* `ProbabilityTheory.integral_max_zero_gaussianReal`: the mean of the positive part of a centered
  Gaussian variable of variance `v` is `√(v / (2π))`.
* `ProbabilityTheory.integral_iSup_multivariateGaussian_eq_zero_iff`: the maximum of the coordinates
  has mean `0` under a centered multivariate Gaussian law if and only if the coordinates are almost
  surely equal.

## Implementation notes

If `Y ≤ M` almost surely, the moment generating functions satisfy `𝔼[exp (t Y)] ≤ 𝔼[exp (t M)]` and
`𝔼[exp (-t M)] ≤ 𝔼[exp (-t Y)]` for `t > 0`. For Gaussian variables, the two inequalities together
say that `|Var Y - Var M| t` is bounded in `t`, so the variances are equal. If `Y` and `Z` are both
at most `M`, then so is `(Y + Z) / 2`, and the three variables have the variance of `M`: the
parallelogram identity gives `Var (Y - Z) = 0`.

The statements that do not use the Gaussian laws, on the integral of the supremum of finitely many
functions with the same integral, are in `LMLExplore.MeasureTheory.Integral.Bochner.Basic`.

The results on variables that are at most a Gaussian variable are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/Majorant.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. `integral_max_zero_gaussianReal` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/Real.lean` of the same project at
the same commit.
-/

public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

namespace HasGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y Z M : Ω → ℝ} {m : ℝ}

/-- Two Gaussian variables, one of which is almost surely at most the other, have the same
variance. They need not be jointly Gaussian. -/
theorem variance_eq_of_ae_le (hY : HasGaussianLaw Y P) (hM : HasGaussianLaw M P)
    (h : Y ≤ᵐ[P] M) : Var[Y; P] = Var[M; P] := by
  have hY' := hY.hasLaw_gaussianReal
  have hM' := hM.hasLaw_gaussianReal
  -- Compare the moment generating functions of `Y` and `M` at `t` and at `-t`.
  have key (t : ℝ) (ht : 0 < t) : |Var[Y; P] - Var[M; P]| * t ≤ 2 * (P[M] - P[Y]) := by
    have h1 := mgf_mono_of_nonneg h ht.le (hM'.integrable_comp (integrable_exp_mul_gaussianReal t))
    have h2 := mgf_anti_of_nonpos h (neg_nonpos.2 ht.le)
      (hY'.integrable_comp (integrable_exp_mul_gaussianReal (-t)))
    rw [mgf_gaussianReal hY', mgf_gaussianReal hM', exp_le_exp] at h1 h2
    simp only [coe_toNNReal _ (variance_nonneg _ _)] at h1 h2
    refine le_of_mul_le_mul_right ?_ ht
    rcases abs_cases (Var[Y; P] - Var[M; P]) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith
  by_contra! hne
  have hpos : 0 < |Var[Y; P] - Var[M; P]| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨t, ht⟩ := exists_gt (max 0 (2 * (P[M] - P[Y]) / |Var[Y; P] - Var[M; P]|))
  rw [max_lt_iff, div_lt_iff₀' hpos] at ht
  exact (key t ht.1).not_gt ht.2

/-- If two jointly Gaussian variables `Y` and `Z` are both almost surely at most a Gaussian variable
`M`, then `Y - Z` has variance `0`. The means of `Y`, `Z` and `M` are arbitrary, and `M` need not be
jointly Gaussian with `Y` and `Z`. -/
theorem variance_sub_eq_zero_of_ae_le (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P)
    (hM : HasGaussianLaw M P) (hY : Y ≤ᵐ[P] M) (hZ : Z ≤ᵐ[P] M) : Var[Y - Z; P] = 0 := by
  have := hYZ.isProbabilityMeasure
  -- The average of `Y` and `Z` is Gaussian and at most `M`.
  have hle : (2⁻¹ : ℝ) • (Y + Z) ≤ᵐ[P] M := by
    filter_upwards [hY, hZ] with ω h1 h2
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  have hA := (hYZ.add.smul 2⁻¹).variance_eq_of_ae_le hM hle
  rw [variance_smul, variance_add hYZ.fst.memLp_two hYZ.snd.memLp_two] at hA
  rw [variance_sub hYZ.fst.memLp_two hYZ.snd.memLp_two]
  linarith [hYZ.fst.variance_eq_of_ae_le hM hY, hYZ.snd.variance_eq_of_ae_le hM hZ]

/-- If two jointly Gaussian variables `Y` and `Z` with the same mean are both almost surely at most
a Gaussian variable `M`, then `Y = Z` almost surely. The mean of `M` is arbitrary, and `M` need not
be jointly Gaussian with `Y` and `Z`. -/
theorem ae_eq_of_ae_le (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hM : HasGaussianLaw M P)
    (hmean : P[Y] = P[Z]) (hY : Y ≤ᵐ[P] M) (hZ : Z ≤ᵐ[P] M) : Y =ᵐ[P] Z := by
  have := hYZ.isProbabilityMeasure
  filter_upwards [ae_eq_integral_of_variance_eq_zero hYZ.sub.memLp_two
    (hYZ.variance_sub_eq_zero_of_ae_le hM hY hZ)] with ω hω
  rwa [integral_sub' hYZ.fst.integrable hYZ.snd.integrable, hmean, sub_self, Pi.sub_apply,
    sub_eq_zero] at hω

section Vector

variable {ι : Type*} [Finite ι] {X : ι → Ω → ℝ}

/-- The maximum of the coordinates of a Gaussian vector whose coordinates have the same mean, for
example a centered one, has a Gaussian law if and only if the coordinates are almost surely equal.
The covariance of the vector may be degenerate. -/
theorem hasGaussianLaw_iSup_iff_ae_eq (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (hm : ∀ i, P[X i] = m) :
    HasGaussianLaw (fun ω ↦ ⨆ i, X i ω) P ↔ ∀ᵐ ω ∂P, ∀ i j, X i ω = X j ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle (i : ι) : X i ≤ᵐ[P] fun ω ↦ ⨆ i, X i ω :=
      ae_of_all _ fun ω ↦ Finite.le_ciSup (X · ω) i
    exact ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hX.prodMk i j).ae_eq_of_ae_le h ((hm i).trans (hm j).symm) (hle i) (hle j)
  · rcases isEmpty_or_nonempty ι with hι | hι
    · -- The supremum of an empty family of real numbers is `0`.
      have := hX.isProbabilityMeasure
      simp only [Real.iSup_of_isEmpty]
      exact ⟨by fun_prop, by rw [Measure.map_const, measure_univ, one_smul]; infer_instance⟩
    · refine (hX.eval (Classical.arbitrary ι)).congr ?_
      filter_upwards [h] with ω hω
      simp [hω _ (Classical.arbitrary ι)]

/-- The mean of the maximum of the coordinates of a nonempty Gaussian vector whose coordinates have
mean `m` is larger than `m` if and only if the maximum does not have a Gaussian law. For a centered
vector, the mean of the maximum is positive unless the maximum is Gaussian. -/
theorem lt_integral_iSup_iff_not_hasGaussianLaw [Nonempty ι]
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P) (hm : ∀ i, P[X i] = m) :
    m < ∫ ω, ⨆ i, X i ω ∂P ↔ ¬ HasGaussianLaw (fun ω ↦ ⨆ i, X i ω) P := by
  rw [hX.hasGaussianLaw_iSup_iff_ae_eq hm,
    lt_integral_iSup_iff_not_ae_eq (fun i ↦ (hX.eval i).integrable) hm]

end Vector

/-- The mean of the maximum of two jointly Gaussian variables `Y` and `Z` of mean `m` is
`m + s / √(2π)`, where `s²` is the variance of `Y - Z`. -/
theorem integral_max (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, Z ω)) P) (hY : P[Y] = m)
    (hZ : P[Z] = m) :
    ∫ ω, max (Y ω) (Z ω) ∂P = m + √Var[Y - Z; P] / √(2 * π) := by
  have hsub : HasLaw (Y - Z) (gaussianReal 0 Var[Y - Z; P].toNNReal) P := by
    simpa only [integral_sub' hYZ.fst.integrable hYZ.snd.integrable, hY, hZ, sub_self] using
      hYZ.sub.hasLaw_gaussianReal
  have habs : ∫ ω, |Y ω - Z ω| ∂P = 2 * (√Var[Y - Z; P] / √(2 * π)) := by
    calc ∫ ω, |Y ω - Z ω| ∂P = ∫ x, |x| ∂gaussianReal 0 Var[Y - Z; P].toNNReal :=
          hsub.integral_comp (f := fun x ↦ |x|) (by fun_prop)
      _ = √(2 ^ 2 * (Var[Y - Z; P] / (2 * π))) := by
          rw [TauCeti.Probability.integral_abs_gaussianReal, coe_toNNReal _ (variance_nonneg _ _)]
          congr 1
          field_simp
      _ = 2 * (√Var[Y - Z; P] / √(2 * π)) := by
          rw [sqrt_mul (by positivity), sqrt_sq zero_le_two, sqrt_div' _ (by positivity)]
  have hmax (ω : Ω) : max (Y ω) (Z ω) = 2⁻¹ * (Y ω + Z ω + |Y ω - Z ω|) := by
    linarith [max_add_min (Y ω) (Z ω), max_sub_min_eq_abs' (Y ω) (Z ω)]
  simp_rw [hmax]
  rw [integral_const_mul, integral_add hYZ.fun_add.integrable hYZ.fun_sub.integrable.abs,
    integral_add hYZ.fst.integrable hYZ.snd.integrable, hY, hZ, habs]
  ring

end HasGaussianLaw

/-- The mean of the positive part of a centered Gaussian variable of variance `v` is
`√(v / (2π))`. -/
theorem integral_max_zero_gaussianReal (v : ℝ≥0) :
    ∫ x, max x 0 ∂gaussianReal 0 v = √(v / (2 * π)) := by
  have h : HasGaussianLaw (fun x : ℝ ↦ (x, (0 : ℝ))) (gaussianReal 0 v) :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable (ContinuousLinearMap.inl ℝ ℝ ℝ) (by fun_prop)
  have hsub : (fun x : ℝ ↦ x) - (fun _ ↦ 0) = id := by
    ext x
    simp
  simpa [hsub] using h.integral_max (m := 0) (by simp) (by simp)

/-- **The mean of the maximum of a centered Gaussian vector** is zero exactly when its coordinates
are almost surely equal. The matrix `S` is arbitrary: `multivariateGaussian 0 S` is the Dirac
measure at `0` if `S` is not positive semidefinite. -/
theorem integral_iSup_multivariateGaussian_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} :
    ∫ x, ⨆ j, x j ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S = 0 ↔
      ∀ᵐ x ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S, ∀ j k, x j = x k := by
  have hX (j : ι) : HasGaussianLaw (fun x : EuclideanSpace ℝ ι ↦ x j)
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) :=
    IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)
  exact integral_iSup_eq_iff_ae_eq (fun j ↦ (hX j).integrable) fun j ↦ by simp

end ProbabilityTheory
