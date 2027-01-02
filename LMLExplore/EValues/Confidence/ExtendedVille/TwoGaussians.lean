/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Gaussian

import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import LMLExplore.Probability.Distributions.Gaussian.Real
import LMLExplore.Probability.Distributions.Gaussian.Tail
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# A unimodal prior on a Gaussian mean with an extended Ville set that is not an interval

The extended Ville sets of a Gaussian mean are intervals when the marginal density of one
observation is log-concave (`ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF`). It is
not enough that the prior is symmetric and unimodal. The prior
`(1 - 10⁻⁸) 𝒩(0, 10⁻⁴) + 10⁻⁸ 𝒩(0, 100)` has a smooth density, even and strictly decreasing on
`[0, ∞)`. For one observation `10.3` of variance `1`, the extended Ville set at level `1 / 5`
contains `5.6` and the observation `10.3`, but not `7` [EVR26, Note 65].

## Main definitions

* `ProbabilityTheory.twoGaussiansPrior`: the prior.
* `ProbabilityTheory.twoGaussiansPDFReal`: its density.

## Main statements

* `ProbabilityTheory.twoGaussiansPrior_eq_withDensity`,
  `ProbabilityTheory.contDiff_twoGaussiansPDFReal`, `ProbabilityTheory.twoGaussiansPDFReal_neg`,
  `ProbabilityTheory.strictAntiOn_twoGaussiansPDFReal`: the prior has the density
  `twoGaussiansPDFReal`, which is smooth, even, and strictly decreasing on `[0, ∞)`.
* `ProbabilityTheory.gaussianConvPDFReal_twoGaussiansPrior`: the marginal density of an observation
  is a mixture of two Gaussian densities.
* `ProbabilityTheory.not_ordConnected_extendedVilleSet_twoGaussiansPrior`: for the variance `1` and
  the observation `10.3`, the extended Ville set at level `1 / 5` is not an interval.

## Implementation notes

A parameter `θ` is in the set at level `α` if and only if `α` is at most
`∫ min (φ s) (φ y / m y * m s) ds`, for the density `φ` of `𝒩(θ, 1)`, the marginal density `m` and
the observation `y` (`extendedVilleCalibration_mixtureLikelihoodRatio_gaussianPDF`). The three
comparisons with `1 / 5` bound the integrand on intervals and half-lines. The numerical values that
remain follow from bounds of `π` and `e`, from Taylor polynomials of the exponential, and from the
partial sums of the series of `∫_0^x exp (-u² / 2) du`.

This file is adapted from `EValuesResearch/Results/ExtendedVille/TwoGaussians.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open MeasureTheory Set LMLExplore
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

variable {v : ℝ≥0}

/-! ### The prior -/

/-- The probability measure `(1 - 10⁻⁸) 𝒩(0, 10⁻⁴) + 10⁻⁸ 𝒩(0, 100)` on `ℝ` [EVR26, Note 65]: a
prior concentrated near `0`, with a small and wide second component. -/
noncomputable def twoGaussiansPrior : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / 10 ^ 8) • gaussianReal 0 (1 / 10 ^ 4) +
    ENNReal.ofReal (1 / 10 ^ 8) • gaussianReal 0 100

lemma twoGaussiansPrior_def : twoGaussiansPrior =
    ENNReal.ofReal (1 - 1 / 10 ^ 8) • gaussianReal 0 (1 / 10 ^ 4) +
      ENNReal.ofReal (1 / 10 ^ 8) • gaussianReal 0 100 := (rfl)

/-- The density of `twoGaussiansPrior`. -/
noncomputable def twoGaussiansPDFReal (x : ℝ) : ℝ :=
  (1 - 1 / 10 ^ 8) * gaussianPDFReal 0 (1 / 10 ^ 4) x + 1 / 10 ^ 8 * gaussianPDFReal 0 100 x

lemma twoGaussiansPDFReal_def (x : ℝ) : twoGaussiansPDFReal x =
    (1 - 1 / 10 ^ 8) * gaussianPDFReal 0 (1 / 10 ^ 4) x +
      1 / 10 ^ 8 * gaussianPDFReal 0 100 x := (rfl)

instance isProbabilityMeasure_twoGaussiansPrior : IsProbabilityMeasure twoGaussiansPrior where
  measure_univ := by
    simp only [twoGaussiansPrior_def, add_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- The density of `twoGaussiansPrior` is positive. -/
lemma twoGaussiansPDFReal_pos (x : ℝ) : 0 < twoGaussiansPDFReal x := by
  rw [twoGaussiansPDFReal_def]
  exact add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ (by positivity)))
    (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ (by positivity)))

/-- The density of `twoGaussiansPrior` is smooth. -/
@[fun_prop]
lemma contDiff_twoGaussiansPDFReal {n : WithTop ℕ∞} : ContDiff ℝ n twoGaussiansPDFReal := by
  have h (u : ℝ≥0) : ContDiff ℝ n (gaussianPDFReal 0 u) :=
    TauCeti.Probability.contDiff_gaussianPDFReal 0 u
  rw [funext twoGaussiansPDFReal_def]
  exact (contDiff_const.mul (h _)).add (contDiff_const.mul (h _))

/-- `twoGaussiansPrior` has the density `twoGaussiansPDFReal`. -/
theorem twoGaussiansPrior_eq_withDensity :
    twoGaussiansPrior = volume.withDensity fun x ↦ ENNReal.ofReal (twoGaussiansPDFReal x) := by
  have hw : (0 : ℝ) ≤ 1 - 1 / 10 ^ 8 := by norm_num
  rw [twoGaussiansPrior_def, gaussianReal_of_var_ne_zero 0 (by positivity),
    gaussianReal_of_var_ne_zero 0 (by positivity), ← withDensity_smul _ (by fun_prop),
    ← withDensity_smul _ (by fun_prop), ← withDensity_add_left (by fun_prop)]
  congr with x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF_def, twoGaussiansPDFReal_def]
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
    (mul_nonneg hw (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]

/-- The density of `twoGaussiansPrior` is even. -/
@[simp]
lemma twoGaussiansPDFReal_neg (x : ℝ) : twoGaussiansPDFReal (-x) = twoGaussiansPDFReal x := by
  simp [twoGaussiansPDFReal_def, TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- **The prior is unimodal**: its density is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_twoGaussiansPDFReal : StrictAntiOn twoGaussiansPDFReal (Ici 0) := by
  intro x hx y hy hxy
  rw [twoGaussiansPDFReal_def, twoGaussiansPDFReal_def]
  exact add_lt_add
    (mul_lt_mul_of_pos_left (strictAntiOn_gaussianPDFReal 0 (by positivity) hx hy hxy)
      (by norm_num))
    (mul_lt_mul_of_pos_left (strictAntiOn_gaussianPDFReal 0 (by positivity) hx hy hxy)
      (by positivity))

/-! ### The marginal density of an observation -/

/-- For the prior `twoGaussiansPrior` and observations of variance `v ≠ 0`, the marginal density of
an observation is `(1 - 10⁻⁸) f + 10⁻⁸ g`, with `f` and `g` the densities of `𝒩(0, 10⁻⁴ + v)` and
`𝒩(0, 100 + v)`. -/
theorem gaussianConvPDFReal_twoGaussiansPrior (hv : v ≠ 0) (x : ℝ) :
    gaussianConvPDFReal twoGaussiansPrior v x =
      (1 - 1 / 10 ^ 8) * gaussianPDFReal 0 (1 / 10 ^ 4 + v) x +
        1 / 10 ^ 8 * gaussianPDFReal 0 (100 + v) x := by
  have h (c : ℝ) (u : ℝ≥0) :
      ∫⁻ θ, gaussianPDF θ v x ∂(ENNReal.ofReal c • gaussianReal 0 u) ≠ ∞ := by
    have := Measure.smul_finite (gaussianReal 0 u) (ENNReal.ofReal_ne_top (r := c))
    exact lintegral_gaussianPDF_mean_ne_top _ v x
  rw [twoGaussiansPrior_def, gaussianConvPDFReal_add_measure (h _ _) (h _ _),
    gaussianConvPDFReal_smul_measure, gaussianConvPDFReal_smul_measure,
    gaussianConvPDFReal_gaussianReal _ _ hv, gaussianConvPDFReal_gaussianReal _ _ hv,
    ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]

/-- The marginal density is nonincreasing on `[0, ∞)`. -/
private lemma antitoneOn_marginal :
    AntitoneOn (gaussianConvPDFReal twoGaussiansPrior 1) (Ici 0) := by
  intro x hx y hy hxy
  rw [gaussianConvPDFReal_twoGaussiansPrior one_ne_zero,
    gaussianConvPDFReal_twoGaussiansPrior one_ne_zero]
  have h (u : ℝ≥0) := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 u hx hy hxy
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by norm_num))
    (mul_le_mul_of_nonneg_left (h _) (by positivity))

/-! ### Numerical values

All the densities at the observation are written as multiples of `(√(2 π))⁻¹`, the maximum of the
density of `𝒩(0, 1)`. -/

/-- For a natural number `k`, `exp (-(k + x)) = exp (-x) / e ^ k`. -/
private lemma exp_neg_natCast_add (k : ℕ) (x : ℝ) :
    Real.exp (-(k + x)) = Real.exp (-x) / Real.exp 1 ^ k := by
  rw [Real.exp_one_pow, ← Real.exp_sub]
  ring_nf

private lemma inv_sqrt_two_pi_le : (√(2 * Real.pi))⁻¹ ≤ 0.4 := by
  have h : 2.5 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

private lemma le_inv_sqrt_two_pi : 0.398 ≤ (√(2 * Real.pi))⁻¹ := by
  have h : √(2 * Real.pi) ≤ 2.51 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  exact le_trans (by norm_num) (inv_anti₀ (by positivity) h)

/-- A Gaussian density of variance `1`. -/
private lemma gaussianPDFReal_one (θ x : ℝ) :
    gaussianPDFReal θ 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-((x - θ) ^ 2 / 2)) := by
  simp [gaussianPDFReal_def, neg_div]

/-- A centered Gaussian density. -/
private lemma gaussianPDFReal_zero_eq (u : ℝ≥0) (x : ℝ) : gaussianPDFReal 0 u x =
    (√(2 * Real.pi))⁻¹ * ((√u)⁻¹ * Real.exp (-(x ^ 2 / (2 * u)))) := by
  simp only [gaussianPDFReal_def, sub_zero, neg_div]
  rw [Real.sqrt_mul (by positivity), mul_inv, mul_assoc]

/-- The first component of the marginal density. -/
private lemma gaussianPDFReal_marginal_fst (x : ℝ) : gaussianPDFReal 0 (1 / 10 ^ 4 + 1) x =
    (√(2 * Real.pi))⁻¹ * ((√1.0001)⁻¹ * Real.exp (-(x ^ 2 / 2.0002))) := by
  have h : ((1 / 10 ^ 4 + 1 : ℝ≥0) : ℝ) = 1.0001 := by
    push_cast
    norm_num
  rw [gaussianPDFReal_zero_eq, h]
  norm_num

/-- The second component of the marginal density. -/
private lemma gaussianPDFReal_marginal_snd (x : ℝ) : gaussianPDFReal 0 (100 + 1) x =
    (√(2 * Real.pi))⁻¹ * ((√101)⁻¹ * Real.exp (-(x ^ 2 / 202))) := by
  have h : ((100 + 1 : ℝ≥0) : ℝ) = 101 := by
    push_cast
    norm_num
  rw [gaussianPDFReal_zero_eq, h]
  norm_num

/-- A lower bound of the marginal density at the observation. -/
private lemma le_marginal :
    (√(2 * Real.pi))⁻¹ * 5.8e-10 ≤ gaussianConvPDFReal twoGaussiansPrior 1 10.3 := by
  have h1 : 0.099 ≤ (√101)⁻¹ := by
    have h : √101 ≤ 10.05 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact le_trans (by norm_num) (inv_anti₀ (by positivity) h)
  have h2 : 0.588 ≤ Real.exp (-(10.3 ^ 2 / 202)) :=
    le_trans (by norm_num) (Real.cubic_le_exp _)
  have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have h4 : 0 ≤ (1 - 1 / 10 ^ 8 : ℝ) * gaussianPDFReal 0 (1 / 10 ^ 4 + 1) 10.3 :=
    mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)
  have hN : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  rw [gaussianConvPDFReal_twoGaussiansPrior one_ne_zero, gaussianPDFReal_marginal_snd]
  refine le_add_of_nonneg_of_le h4 ?_
  rw [mul_left_comm]
  gcongr
  linarith

/-- An upper bound of the marginal density at the observation. -/
private lemma marginal_le :
    gaussianConvPDFReal twoGaussiansPrior 1 10.3 ≤ (√(2 * Real.pi))⁻¹ * 6.3e-10 := by
  -- the first component is negligible
  have h1 : (√1.0001)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have h2 : Real.exp (-(10.3 ^ 2 / 2.0002)) ≤ 1e-12 := by
    refine (Real.exp_le_exp.2 (by norm_num : _ ≤ -(((53 : ℕ) : ℝ) + 0))).trans ?_
    rw [exp_neg_natCast_add, neg_zero, Real.exp_zero]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 53)).trans (by norm_num)
  have h3 := mul_le_mul h1 h2 (by positivity) zero_le_one
  -- the second component
  have h4 : (√101)⁻¹ ≤ 0.1 := by
    have h : 10 ≤ √101 := Real.le_sqrt_of_sq_le (by norm_num)
    exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
  have h5 : Real.exp (-(10.3 ^ 2 / 202)) ≤ 0.62 :=
    (Real.exp_le_one_add_add_sq_div_two_of_nonpos (by norm_num)).trans (by norm_num)
  have h6 := mul_le_mul h4 h5 (by positivity) (by norm_num)
  have hN : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  rw [gaussianConvPDFReal_twoGaussiansPrior one_ne_zero, gaussianPDFReal_marginal_fst,
    gaussianPDFReal_marginal_snd, mul_left_comm, mul_left_comm (1 / 10 ^ 8 : ℝ), ← mul_add]
  gcongr
  linarith

/-! ### The calibration at three parameters -/

/-- The integrand of the calibration at the parameter `θ`. -/
private noncomputable def calibrationIntegrand (θ x : ℝ) : ℝ :=
  min (gaussianPDFReal θ 1 x) (gaussianPDFReal θ 1 10.3 /
    gaussianConvPDFReal twoGaussiansPrior 1 10.3 * gaussianConvPDFReal twoGaussiansPrior 1 x)

private lemma marginal_pos (x : ℝ) : 0 < gaussianConvPDFReal twoGaussiansPrior 1 x :=
  gaussianConvPDFReal_pos one_ne_zero (lintegral_gaussianPDF_mean_ne_top _ 1 x)

private lemma calibrationIntegrand_def (θ x : ℝ) : calibrationIntegrand θ x =
    min (gaussianPDFReal θ 1 x) (gaussianPDFReal θ 1 10.3 /
      gaussianConvPDFReal twoGaussiansPrior 1 10.3 * gaussianConvPDFReal twoGaussiansPrior 1 x) :=
  (rfl)

private lemma calibrationIntegrand_le_gaussianPDFReal (θ x : ℝ) :
    calibrationIntegrand θ x ≤ gaussianPDFReal θ 1 x := by
  rw [calibrationIntegrand_def]
  exact min_le_left _ _

private lemma calibrationIntegrand_le_mul_marginal (θ x : ℝ) :
    calibrationIntegrand θ x ≤ gaussianPDFReal θ 1 10.3 /
      gaussianConvPDFReal twoGaussiansPrior 1 10.3 * gaussianConvPDFReal twoGaussiansPrior 1 x := by
  rw [calibrationIntegrand_def]
  exact min_le_right _ _

private lemma calibrationIntegrand_nonneg (θ x : ℝ) : 0 ≤ calibrationIntegrand θ x := by
  rw [calibrationIntegrand_def]
  exact le_min (gaussianPDFReal_nonneg _ _ _)
    (mul_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) (marginal_pos _).le) (marginal_pos _).le)

private lemma integrable_calibrationIntegrand (θ : ℝ) : Integrable (calibrationIntegrand θ) := by
  have h : Continuous (gaussianConvPDFReal twoGaussiansPrior 1) :=
    (contDiff_gaussianConvPDFReal (n := 0) (lintegral_gaussianPDF_mean_ne_top _ 1)).continuous
  refine (integrable_gaussianPDFReal θ 1).mono' (by
    rw [funext (calibrationIntegrand_def θ)]
    fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (calibrationIntegrand_nonneg θ x)]
  exact calibrationIntegrand_le_gaussianPDFReal θ x

private lemma mem_extendedVilleSet_twoGaussiansPrior_iff (θ : ℝ) :
    θ ∈ extendedVilleSet volume (fun θ ↦ gaussianPDF θ 1) twoGaussiansPrior (1 / 5) ![10.3] ↔
      1 / 5 ≤ ∫ x, calibrationIntegrand θ x := by
  have h : (1 / 5 : ℝ≥0∞) = ENNReal.ofReal (1 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  -- the sample has size `1` and mean `10.3`
  have hc : (1 : ℝ≥0) / Fintype.card (Fin 1) = 1 := by simp
  have hy : 𝔼 i, (![10.3] : Fin 1 → ℝ) i = 10.3 := by simp
  rw [mem_extendedVilleSet_iff, extendedVilleCalibration_mixtureLikelihoodRatio_gaussianPDF
    (lintegral_gaussianPDF_mean_ne_top _ 1), hc, hy]
  simp only [← calibrationIntegrand_def]
  rw [h, ENNReal.ofReal_le_ofReal_iff (integral_nonneg (calibrationIntegrand_nonneg θ))]

/-- At the observation, the integrand is the Gaussian density on `[9.3, 10.3]`: the marginal density
is nonincreasing there. -/
private lemma le_integral_calibrationIntegrand_right :
    1 / 5 ≤ ∫ x, calibrationIntegrand 10.3 x := by
  have hle : ∀ x ∈ Ioc (9.3 : ℝ) 10.3, 0.2 ≤ calibrationIntegrand 10.3 x := by
    intro x hx
    have h1 : gaussianPDFReal 10.3 1 x ≤ gaussianPDFReal 10.3 1 10.3 :=
      TauCeti.Probability.gaussianPDFReal_le_self _ _ _
    have h2 : gaussianConvPDFReal twoGaussiansPrior 1 10.3 ≤
        gaussianConvPDFReal twoGaussiansPrior 1 x :=
      antitoneOn_marginal (mem_Ici.2 (by linarith [hx.1])) (mem_Ici.2 (by norm_num)) hx.2
    have h3 : calibrationIntegrand 10.3 x = gaussianPDFReal 10.3 1 x := by
      rw [calibrationIntegrand_def]
      refine min_eq_left (h1.trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (marginal_pos _)]
      exact mul_le_mul_of_nonneg_left h2 (gaussianPDFReal_nonneg _ _ _)
    have h4 : 0.6 ≤ Real.exp (-((x - 10.3) ^ 2 / 2)) := by
      refine le_trans (le_trans (by norm_num) (Real.cubic_le_exp (-(1 / 2)))) ?_
      refine Real.exp_le_exp.2 ?_
      nlinarith [hx.1, hx.2]
    rw [h3, gaussianPDFReal_one]
    exact le_trans (by norm_num) (mul_le_mul le_inv_sqrt_two_pi h4 (by norm_num) (by positivity))
  have hint := integrable_calibrationIntegrand 10.3
  calc (1 / 5 : ℝ) = ∫ _ in Ioc (9.3 : ℝ) 10.3, 0.2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]
        norm_num
    _ ≤ ∫ x in Ioc (9.3 : ℝ) 10.3, calibrationIntegrand 10.3 x :=
        setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioc hle
    _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ (calibrationIntegrand_nonneg _))

/-- The marginal density is at least `0.99` times the density of `𝒩(0, 1)`. -/
private lemma mul_exp_le_marginal (x : ℝ) :
    (√(2 * Real.pi))⁻¹ * (0.99 * Real.exp (-(x ^ 2 / 2))) ≤
      gaussianConvPDFReal twoGaussiansPrior 1 x := by
  have hN : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have h4 : 0.999 ≤ (√1.0001)⁻¹ := by
    have h : √1.0001 ≤ 1.0001 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact le_trans (by norm_num) (inv_anti₀ (by positivity) h)
  have h5 : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2.0002)) := by
    gcongr
    norm_num
  rw [gaussianConvPDFReal_twoGaussiansPrior one_ne_zero, gaussianPDFReal_marginal_fst]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  rw [mul_left_comm (1 - 1 / 10 ^ 8 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  calc 0.99 * Real.exp (-(x ^ 2 / 2))
      ≤ (1 - 1 / 10 ^ 8) * 0.999 * Real.exp (-(x ^ 2 / 2.0002)) := by
        gcongr
        norm_num
    _ ≤ (1 - 1 / 10 ^ 8) * ((√1.0001)⁻¹ * Real.exp (-(x ^ 2 / 2.0002))) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        gcongr

private lemma exp_mul_le_exp_neg : Real.exp 10.08 * 6.3e-10 ≤ 0.99 * Real.exp (-11.045) := by
  have h2 : 6.3e-10 ≤ 0.99 * Real.exp (-(((21 : ℕ) : ℝ) + 0.125)) := by
    rw [exp_neg_natCast_add, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (6.3e-10 : ℝ) * Real.exp 1 ^ 21 ≤ 6.3e-10 * 2.7183 ^ 21 := by
          gcongr
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ ≤ 0.99 * (-0.125 + 1) := by norm_num
      _ ≤ _ := by
          gcongr
          exact Real.add_one_le_exp _
  calc Real.exp 10.08 * 6.3e-10
      ≤ Real.exp 10.08 * (0.99 * Real.exp (-(((21 : ℕ) : ℝ) + 0.125))) := by gcongr
    _ = 0.99 * Real.exp (-11.045) := by
        rw [mul_left_comm, ← Real.exp_add]
        norm_num

/-- At the parameter `5.6`, the marginal density multiplied by the ratio of the two densities at the
observation is at least the density of `𝒩(5.6, 1)` multiplied by `exp (5.6 * (4.6 - x))`, a factor
which is at least `1` for `x ≤ 4.6`. -/
private lemma gaussianPDFReal_mul_exp_le (x : ℝ) :
    gaussianPDFReal 5.6 1 x * Real.exp (5.6 * (4.6 - x)) ≤ gaussianPDFReal 5.6 1 10.3 /
      gaussianConvPDFReal twoGaussiansPrior 1 10.3 * gaussianConvPDFReal twoGaussiansPrior 1 x := by
  have hN : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have h6 : gaussianPDFReal 5.6 1 x * Real.exp (5.6 * (4.6 - x)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * Real.exp 10.08 := by
    rw [gaussianPDFReal_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ (marginal_pos _), h6]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * Real.exp 10.08 *
        gaussianConvPDFReal twoGaussiansPrior 1 10.3
      ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * Real.exp 10.08 *
        ((√(2 * Real.pi))⁻¹ * 6.3e-10) := by
        gcongr
        exact marginal_le
    _ = (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
        (Real.exp 10.08 * 6.3e-10) := by ring
    _ ≤ (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
        (0.99 * Real.exp (-11.045)) := by
        gcongr ?_ * ?_
        exact exp_mul_le_exp_neg
    _ = gaussianPDFReal 5.6 1 10.3 *
        ((√(2 * Real.pi))⁻¹ * (0.99 * Real.exp (-(x ^ 2 / 2)))) := by
        rw [gaussianPDFReal_one]
        norm_num
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_exp_le_marginal x) (gaussianPDFReal_nonneg _ _ _)

/-- The mass of `𝒩(5.6, 1)` below `4.6`. -/
private lemma le_measureReal_Iic :
    1 / 2 - (√(2 * Real.pi))⁻¹ * 0.8584 ≤ (gaussianReal 5.6 1).real (Iic 4.6) := by
  have h2 : ∫ u in 0..((5.6 : ℝ) - 4.6), Real.exp (-((2 * ((1 : ℝ≥0) : ℝ))⁻¹ * u ^ 2)) ≤
      0.8584 := by
    have h := Real.neg_one_pow_mul_integral_exp_neg_mul_sq_sub_sum_range_nonneg 3
      (a := (2 * ((1 : ℝ≥0) : ℝ))⁻¹) (x := 5.6 - 4.6) (by positivity) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have h3 := measureReal_Iic_gaussianReal_eq_sub_integral 5.6 one_ne_zero 4.6
  rw [NNReal.coe_one, mul_one] at h3
  rw [h3]
  gcongr
  simpa using h2

/-- The parameter `5.6` is in the set: the integrand is at least the Gaussian density before `4.6`,
and at least this density multiplied by an exponential factor after `4.6`. -/
private lemma le_integral_calibrationIntegrand_left :
    1 / 5 ≤ ∫ x, calibrationIntegrand 5.6 x := by
  have hN : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have hint := integrable_calibrationIntegrand 5.6
  have hf0 (x : ℝ) : 0 ≤ gaussianPDFReal 5.6 1 x := gaussianPDFReal_nonneg _ _ _
  have hf (x : ℝ) : gaussianPDFReal 5.6 1 x * Real.exp (5.6 * (4.6 - x)) =
      Real.exp 10.08 * gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_one, gaussianPDFReal_one, mul_assoc, mul_left_comm (Real.exp 10.08),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  -- the half-line on the left
  have h1 : 1 / 2 - (√(2 * Real.pi))⁻¹ * 0.8584 ≤
      ∫ x in Iic (4.6 : ℝ), calibrationIntegrand 5.6 x := by
    calc 1 / 2 - (√(2 * Real.pi))⁻¹ * 0.8584
        ≤ (gaussianReal 5.6 1).real (Iic 4.6) := le_measureReal_Iic
      _ = ∫ x in Iic (4.6 : ℝ), gaussianPDFReal 5.6 1 x :=
          TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral _ one_ne_zero _
      _ ≤ _ := by
          refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
            hint.integrableOn measurableSet_Iic fun x hx ↦ ?_
          rw [calibrationIntegrand_def]
          refine le_min le_rfl (le_trans ?_ (gaussianPDFReal_mul_exp_le x))
          exact le_mul_of_one_le_right (hf0 x) (Real.one_le_exp (by linarith [mem_Iic.1 hx]))
  -- the half-line on the right
  have h4 : (√(2 * Real.pi))⁻¹ * 0.1245 ≤ ∫ x in Ioi (4.6 : ℝ), calibrationIntegrand 5.6 x := by
    have h5 : 0.6 ≤ Real.exp (-((4.6 - 5.6) ^ 2 / 2)) :=
      le_trans (by norm_num) (Real.cubic_le_exp _)
    have h6 := hf 4.6
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, gaussianPDFReal_one] at h6
    calc (√(2 * Real.pi))⁻¹ * 0.1245
        ≤ (√(2 * Real.pi))⁻¹ * (4.6 / (1 + 4.6 ^ 2) * 0.6) := by
          gcongr
          norm_num
      _ ≤ 4.6 / (1 + 4.6 ^ 2) * (Real.exp 10.08 * gaussianPDFReal 0 1 4.6) := by
          rw [← h6, mul_left_comm]
          gcongr
      _ = Real.exp 10.08 * (4.6 / (1 + 4.6 ^ 2) * gaussianPDFReal 0 1 4.6) := by ring
      _ ≤ Real.exp 10.08 * ∫ x in Ioi (4.6 : ℝ), gaussianPDFReal 0 1 x := by
          rw [← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero,
            Measure.measureReal_Ioi_eq_one_sub_cdf, div_mul_eq_mul_div]
          gcongr
          rw [div_le_iff₀' (by norm_num)]
          exact TauCeti.Probability.mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf 4.6
      _ = ∫ x in Ioi (4.6 : ℝ), gaussianPDFReal 5.6 1 x * Real.exp (5.6 * (4.6 - x)) := by
          simp_rw [hf, integral_const_mul]
      _ ≤ _ := by
          refine setIntegral_mono_on (by
            simpa only [hf] using ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn)
            hint.integrableOn measurableSet_Ioi fun x hx ↦ ?_
          rw [calibrationIntegrand_def]
          refine le_min ?_ (gaussianPDFReal_mul_exp_le x)
          exact mul_le_of_le_one_right (hf0 x)
            (Real.exp_le_one_iff.2 (by linarith [mem_Ioi.1 hx]))
  rw [← integral_add_compl (measurableSet_Iic (a := (4.6 : ℝ))) hint, compl_Iic]
  linarith [inv_sqrt_two_pi_le]

/-- The mass above `5.8` of the marginal law of the observation. -/
private lemma setIntegral_marginal_le :
    ∫ x in Ioi (5.8 : ℝ), gaussianConvPDFReal twoGaussiansPrior 1 x ≤ 9.1e-9 := by
  -- the first component
  have h1 : (gaussianReal 0 (1 / 10 ^ 4 + 1)).real (Ici 5.8) ≤ 4.1e-9 := by
    have h2 : (√1.0001)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    have h3 : Real.exp (-(5.8 ^ 2 / 2.0002)) ≤ 5.9e-8 := by
      refine (Real.exp_le_exp.2 (by norm_num : _ ≤ -(((16 : ℕ) : ℝ) + 0.8))).trans ?_
      rw [exp_neg_natCast_add, div_le_iff₀ (by positivity)]
      calc Real.exp (-0.8) ≤ 1 + -0.8 + (-0.8) ^ 2 / 2 :=
            Real.exp_le_one_add_add_sq_div_two_of_nonpos (by norm_num)
        _ ≤ 5.9e-8 * 2.718 ^ 16 := by norm_num
        _ ≤ _ := by
            gcongr
            exact le_trans (by norm_num) Real.exp_one_gt_d9.le
    have h4 := mul_le_mul inv_sqrt_two_pi_le (mul_le_mul h2 h3 (by positivity) zero_le_one)
      (by positivity) (by norm_num)
    refine (measureReal_Ici_gaussianReal_le_div _ (by norm_num)).trans ?_
    rw [gaussianPDFReal_marginal_fst, div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  -- the second component
  have h5 : (gaussianReal 0 (100 + 1)).real (Ici 5.8) ≤ 1 / 2 := by
    refine (measureReal_mono (Ici_subset_Ici.2 (by norm_num : (0 : ℝ) ≤ 5.8))).trans_eq ?_
    simp [measureReal_def]
  simp_rw [gaussianConvPDFReal_twoGaussiansPrior one_ne_zero]
  rw [← integral_Ici_eq_integral_Ioi, integral_add
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn, integral_const_mul,
    integral_const_mul,
    ← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 (by positivity),
    ← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral 0 (by positivity)]
  linarith [measureReal_nonneg (μ := gaussianReal 0 (1 / 10 ^ 4 + 1)) (s := Ici (5.8 : ℝ))]

/-- The mass of `𝒩(7, 1)` below `5.8`. -/
private lemma measureReal_Iic_le : (gaussianReal 7 1).real (Iic 5.8) ≤ 0.117 := by
  have h2 : 0.9635 ≤
      ∫ u in 0..((7 : ℝ) - 5.8), Real.exp (-((2 * ((1 : ℝ≥0) : ℝ))⁻¹ * u ^ 2)) := by
    have h := Real.neg_one_pow_mul_integral_exp_neg_mul_sq_sub_sum_range_nonneg 4
      (a := (2 * ((1 : ℝ≥0) : ℝ))⁻¹) (x := 7 - 5.8) (by positivity) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have h3 := mul_le_mul le_inv_sqrt_two_pi h2 (by norm_num) (by positivity)
  rw [measureReal_Iic_gaussianReal_eq_sub_integral 7 one_ne_zero, NNReal.coe_one, mul_one]
  rw [NNReal.coe_one, mul_one] at h3
  linarith

/-- The ratio of the density of `𝒩(7, 1)` and of the marginal density at the observation. -/
private lemma ratio_le :
    gaussianPDFReal 7 1 10.3 / gaussianConvPDFReal twoGaussiansPrior 1 10.3 ≤ 8e6 := by
  have h5 : Real.exp (-((10.3 - 7) ^ 2 / 2)) ≤ 0.0045 := by
    rw [show -((10.3 - 7) ^ 2 / 2) = -(((5 : ℕ) : ℝ) + 0.445) by norm_num, exp_neg_natCast_add,
      div_le_iff₀ (by positivity)]
    calc Real.exp (-0.445) ≤ 1 + -0.445 + (-0.445) ^ 2 / 2 :=
          Real.exp_le_one_add_add_sq_div_two_of_nonpos (by norm_num)
      _ ≤ 0.0045 * 2.718 ^ 5 := by norm_num
      _ ≤ _ := by
          gcongr
          exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  rw [div_le_iff₀ (marginal_pos _), gaussianPDFReal_one]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-((10.3 - 7) ^ 2 / 2))
      ≤ (√(2 * Real.pi))⁻¹ * 0.0045 := by gcongr
    _ ≤ 8e6 * ((√(2 * Real.pi))⁻¹ * 5.8e-10) := by
        rw [mul_left_comm]
        gcongr
        norm_num
    _ ≤ _ := by
        gcongr
        exact le_marginal

/-- The parameter `7` is not in the set: the integrand is at most the Gaussian density before `5.8`,
and at most a multiple of the marginal density after `5.8`. -/
private lemma integral_calibrationIntegrand_middle_lt :
    ∫ x, calibrationIntegrand 7 x < 1 / 5 := by
  have hint := integrable_calibrationIntegrand 7
  have hm : Integrable (gaussianConvPDFReal twoGaussiansPrior 1) := by
    simp_rw [funext (gaussianConvPDFReal_twoGaussiansPrior one_ne_zero)]
    exact ((integrable_gaussianPDFReal _ _).const_mul _).add
      ((integrable_gaussianPDFReal _ _).const_mul _)
  -- the half-line on the left
  have h1 : ∫ x in Iic (5.8 : ℝ), calibrationIntegrand 7 x ≤ 0.117 := by
    refine (setIntegral_mono_on hint.integrableOn (integrable_gaussianPDFReal 7 1).integrableOn
      measurableSet_Iic fun x _ ↦ calibrationIntegrand_le_gaussianPDFReal 7 x).trans ?_
    rw [← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral _ one_ne_zero]
    exact measureReal_Iic_le
  -- the half-line on the right
  have h6 : ∫ x in Ioi (5.8 : ℝ), calibrationIntegrand 7 x ≤ 8e6 * 9.1e-9 := by
    refine (setIntegral_mono_on hint.integrableOn (hm.const_mul _).integrableOn
      measurableSet_Ioi fun x _ ↦ calibrationIntegrand_le_mul_marginal 7 x).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul ratio_le setIntegral_marginal_le
      (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (marginal_pos x).le) (by norm_num)
  rw [← integral_add_compl (measurableSet_Iic (a := (5.8 : ℝ))) hint, compl_Iic]
  linarith

/-- **A smooth, symmetric and unimodal prior whose extended Ville set is not an interval**
[EVR26, Note 65]: for the prior `(1 - 10⁻⁸) 𝒩(0, 10⁻⁴) + 10⁻⁸ 𝒩(0, 100)` on the mean of Gaussian
observations of variance `1`, the extended Ville set at level `1 / 5` of the observation `10.3` is
not an interval. -/
theorem not_ordConnected_extendedVilleSet_twoGaussiansPrior :
    ¬ (extendedVilleSet volume (fun θ ↦ gaussianPDF θ 1) twoGaussiansPrior (1 / 5)
      ![10.3]).OrdConnected := fun h ↦ by
  have h7mem : (7 : ℝ) ∈ Icc 5.6 10.3 := mem_Icc.2 ⟨by norm_num, by norm_num⟩
  -- `5.6` and `10.3` are in the set, `7` is not
  have h7 := h.out ((mem_extendedVilleSet_twoGaussiansPrior_iff _).2
    le_integral_calibrationIntegrand_left) ((mem_extendedVilleSet_twoGaussiansPrior_iff _).2
    le_integral_calibrationIntegrand_right) h7mem
  exact integral_calibrationIntegrand_middle_lt.not_ge
    ((mem_extendedVilleSet_twoGaussiansPrior_iff _).1 h7)

end ProbabilityTheory
