/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.StudentT.ChiSquared
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Student's and Cauchy's laws as scale mixtures of Gaussian laws

A *scale mixture of Gaussian laws* is a mixture `(fun τ ↦ 𝒩(x₀, 1 / τ)) ∘ₘ μ` of Gaussian laws
of mean `x₀` over a law `μ` of the precision `τ`. It is the law of `x₀ + Z / √T` for a standard
Gaussian variable `Z` independent of `T`, of law `μ`. Here `𝒩(x₀, 1 / τ)` is written
`gaussianReal x₀ τ⁻¹.toNNReal`, which is the point mass at `x₀` for `τ ≤ 0`.

Student's law with `ν > 0` degrees of freedom is the scale mixture over the Gamma law of shape and
rate `ν / 2`: it is the law of `Z / √(V / ν)` for `V` of chi-squared law with `ν` degrees of
freedom (Tau Ceti's `TauCeti.Probability.map_div_sqrt_chiSquaredMeasure`), and `V / ν` has the
Gamma law of shape and rate `ν / 2`.

The Cauchy law of location `x₀` and scale `γ > 0` is the scale mixture centred at `x₀` over the
Gamma law of shape `1 / 2` and rate `γ ^ 2 / 2`, at the level of densities and of measures. For
`τ > 0`, the product of the two densities,
`gammaPDF (1 / 2) (γ ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹ x`, is
`γ / (2 π) * exp (-((x - x₀) ^ 2 + γ ^ 2) τ / 2)`, whose integral over `τ` is the Cauchy density
`γ / (π ((x - x₀) ^ 2 + γ ^ 2))`.

These representations put Student's and Cauchy's laws in the effective null of every null
hypothesis that contains the Gaussian laws of the corresponding location, since the effective
null is closed under mixtures [LRR25, Example 4.9].

## Main statements

* `ProbabilityTheory.map_div_sqrt_gaussianReal_prod_eq_comp`: the law of `Z / √T`, for `Z` standard
  Gaussian independent of `T`, is the scale mixture of the Gaussian laws over the law of `T`.
* `ProbabilityTheory.studentTMeasure_eq_comp_gaussianReal`: Student's law with `ν > 0` degrees of
  freedom is the scale mixture over the Gamma law of shape and rate `ν / 2`.
* `ProbabilityTheory.lintegral_gammaPDF_mul_gaussianPDF_eq_cauchyPDF`: the Cauchy density is the
  mixture of the Gaussian densities of variance `1 / τ` over the Gamma law of shape `1 / 2` and
  rate `γ ^ 2 / 2`.
* `ProbabilityTheory.cauchyMeasure_eq_comp_gaussianReal`: the Cauchy law is the corresponding
  scale mixture of Gaussian laws.

## Implementation notes

The Cauchy statements are adapted from `Larsson2025Numeraire/ForLMLExplore/Probability/
Distributions/Cauchy.lean` in `RemyDegenne/Larsson2025Numeraire` at commit `d4a60a9`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Dividing a standard Gaussian law by `√τ` gives the Gaussian law of variance `1 / τ`; for
`τ ≤ 0`, both sides are the point mass at `0`. -/
lemma gaussianReal_map_div_sqrt (τ : ℝ) :
    (gaussianReal 0 1).map (· / √τ) = gaussianReal 0 τ⁻¹.toNNReal := by
  rw [gaussianReal_map_div_const, zero_div]
  congr 1
  ext
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [Real.sqrt_eq_zero'.2 hτ, Real.toNNReal_of_nonpos (inv_nonpos.2 hτ)]
  · simp [Real.sq_sqrt hτ.le, Real.coe_toNNReal _ (inv_nonneg.2 hτ.le)]

/-- The Gaussian law of mean `x₀` and variance `1 / τ` (the point mass at `x₀` for `τ ≤ 0`) is
measurable in `τ`. -/
@[fun_prop]
lemma measurable_gaussianReal_inv_toNNReal (x₀ : ℝ) :
    Measurable fun τ : ℝ ↦ gaussianReal x₀ τ⁻¹.toNNReal :=
  measurable_gaussianReal.comp (measurable_const.prodMk measurable_inv.real_toNNReal)

/-- **The law of `Z / √T` is a scale mixture of Gaussian laws**: for an s-finite measure `μ`, the
image of `𝒩(0, 1) ⊗ μ` under `(z, τ) ↦ z / √τ` (the law of `Z / √T` for a standard Gaussian
variable `Z` independent of `T` of law `μ`) is the mixture of the Gaussian laws `𝒩(0, 1 / τ)` over
`μ`, with the point mass at `0` for `τ ≤ 0`. -/
lemma map_div_sqrt_gaussianReal_prod_eq_comp (μ : Measure ℝ) [SFinite μ] :
    ((gaussianReal 0 1).prod μ).map (fun z ↦ z.1 / √z.2) =
      (fun τ ↦ gaussianReal 0 τ⁻¹.toNNReal) ∘ₘ μ := by
  ext s hs
  have hf : Measurable fun z : ℝ × ℝ ↦ z.1 / √z.2 := by fun_prop
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs),
    Measure.bind_apply hs (measurable_gaussianReal_inv_toNNReal 0).aemeasurable]
  refine lintegral_congr fun τ ↦ ?_
  rw [← gaussianReal_map_div_sqrt, Measure.map_apply (by fun_prop) hs, Set.preimage_preimage]

/-- **Student's law is a scale mixture of Gaussian laws**: for `ν > 0`, Student's law with `ν`
degrees of freedom is the mixture of the Gaussian laws `𝒩(0, 1 / τ)` over the Gamma law of shape
and rate `ν / 2` of the precision `τ`. -/
lemma studentTMeasure_eq_comp_gaussianReal {ν : ℝ} (hν : 0 < ν) :
    TauCeti.Probability.studentTMeasure ν =
      (fun τ ↦ gaussianReal 0 τ⁻¹.toNNReal) ∘ₘ gammaMeasure (ν / 2) (ν / 2) := by
  have hG : (gammaMeasure (ν / 2) (1 / 2)).map (ν⁻¹ * ·) = gammaMeasure (ν / 2) (ν / 2) := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.2 hν)]
    congr 1
    field_simp
  -- the precision `τ = V / ν` of a chi-squared variable `V` has the Gamma law of shape and rate
  -- `ν / 2`
  have hprod : (gaussianReal 0 1).prod (gammaMeasure (ν / 2) (ν / 2)) =
      ((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))).map (Prod.map id (ν⁻¹ * ·)) := by
    rw [← hG, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  rw [← TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hν,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hν,
    ← map_div_sqrt_gaussianReal_prod_eq_comp, hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp [div_eq_inv_mul]

/-- For `τ > 0`, the product of the Gamma density of shape `1 / 2` and rate `γ ^ 2 / 2` at `τ` and
of the Gaussian density of mean `x₀` and variance `1 / τ` at `x` is
`γ / (2 π) * exp (-((x - x₀) ^ 2 + γ ^ 2) τ / 2)`. -/
private lemma gammaPDFReal_mul_gaussianPDFReal (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gammaPDFReal (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDFReal x₀ τ⁻¹.toNNReal x =
      γ / (2 * π) * rexp (-(((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 * τ)) := by
  have hτ' : τ ^ (1 / 2 - 1 : ℝ) = (√τ)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  have hγ' : ((γ : ℝ) ^ 2 / 2) ^ (1 / 2 : ℝ) = γ / √2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ zero_le_two, Real.sqrt_sq γ.coe_nonneg]
  have hπ' : √(2 * π * τ⁻¹) = √2 * √π / √τ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_inv, div_eq_mul_inv]
  -- unfold both densities at `τ > 0` and collect the constants and the exponents
  rw [gammaPDFReal, ite_eq_left hτ.le, gaussianPDFReal, Real.coe_toNNReal _ (inv_nonneg.2 hτ.le),
    Real.Gamma_one_half_eq, hτ', hγ', hπ']
  have hexp : rexp (-((γ : ℝ) ^ 2 / 2 * τ)) * rexp (-(x - x₀) ^ 2 / (2 * τ⁻¹)) =
      rexp (-(((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 * τ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← hexp]
  field_simp
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]

/-- Almost everywhere in `τ`, the product of the Gamma density of shape `1 / 2` and rate
`γ ^ 2 / 2` at `τ` and of the Gaussian density of mean `x₀` and variance `1 / τ` at `x` is a
multiple of the exponential density of rate `((x - x₀) ^ 2 + γ ^ 2) / 2`. -/
private lemma gammaPDF_mul_gaussianPDF_ae_eq (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    (fun τ ↦ gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x) =ᵐ[volume]
      fun τ ↦ ENNReal.ofReal (γ / (π * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2))) *
        exponentialPDF (((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2) τ := by
  have hA : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
  filter_upwards [Measure.ae_ne volume 0] with τ hτ0
  rcases hτ0.lt_or_gt with hτ | hτ
  · rw [gammaPDF_of_neg hτ, exponentialPDF_eq, ite_eq_right (not_le.2 hτ)]
    simp
  rw [gammaPDF, gaussianPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by norm_num)
      (by positivity) τ), gammaPDFReal_mul_gaussianPDFReal x₀ γ x hτ, exponentialPDF_eq,
    ite_eq_left hτ.le, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  congr 3
  field_simp

/-- **The Cauchy density is a scale mixture of Gaussian densities**: the Cauchy density of location
`x₀` and scale `γ` is the mixture of the Gaussian densities of mean `x₀` and variance `1 / τ` over
the Gamma law of shape `1 / 2` and rate `γ ^ 2 / 2` of `τ`. -/
lemma lintegral_gammaPDF_mul_gaussianPDF_eq_cauchyPDF (x₀ : ℝ) (γ : ℝ≥0) (x : ℝ) :
    ∫⁻ τ, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x =
      cauchyPDF x₀ γ x := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- at `γ = 0`, the Gamma density of rate `0` and the Cauchy density both vanish
    simp [gammaPDF_eq, Real.zero_rpow, cauchyPDF_scale_zero]
  have hc : 0 < ((x - x₀) ^ 2 + (γ : ℝ) ^ 2) / 2 := by positivity
  rw [lintegral_congr_ae (gammaPDF_mul_gaussianPDF_ae_eq x₀ hγ x),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exponentialPDF_eq_one hc,
    mul_one, cauchyPDF_def, cauchyPDFReal_def]
  congr 1
  field_simp

/-- **The Cauchy law is a scale mixture of Gaussian laws**: for `γ ≠ 0`, the Cauchy law of location
`x₀` and scale `γ` is the mixture of the Gaussian laws `𝒩(x₀, 1 / τ)` over the Gamma law of shape
`1 / 2` and rate `γ ^ 2 / 2` of the precision `τ`. -/
lemma cauchyMeasure_eq_comp_gaussianReal (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    cauchyMeasure x₀ γ =
      (fun τ ↦ gaussianReal x₀ τ⁻¹.toNNReal) ∘ₘ gammaMeasure (1 / 2) ((γ : ℝ) ^ 2 / 2) := by
  have hmeas := measurable_gaussianReal_inv_toNNReal x₀
  have hF : Measurable (Function.uncurry fun τ x ↦
      gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x) :=
    ((TauCeti.Probability.measurable_gammaPDF _ _).comp measurable_fst).mul
      (measurable_uncurry_gaussianPDF.comp
        (measurable_const.prodMk (measurable_fst.inv.real_toNNReal.prodMk measurable_snd)))
  ext s hs
  rw [Measure.bind_apply hs hmeas.aemeasurable, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_gammaPDF _ _)
      (show Measurable fun τ : ℝ ↦ gaussianReal x₀ τ⁻¹.toNNReal s from
        (Measure.measurable_coe hs).comp hmeas), cauchyMeasure_of_scale_ne_zero x₀ hγ,
    withDensity_apply _ hs]
  calc ∫⁻ x in s, cauchyPDF x₀ γ x
  _ = ∫⁻ x in s, ∫⁻ τ, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x := by
    simp_rw [lintegral_gammaPDF_mul_gaussianPDF_eq_cauchyPDF x₀ γ]
  _ = ∫⁻ τ, ∫⁻ x in s, gammaPDF (1 / 2) ((γ : ℝ) ^ 2 / 2) τ * gaussianPDF x₀ τ⁻¹.toNNReal x :=
    (lintegral_lintegral_swap hF.aemeasurable).symm
  _ = _ := by
    -- off `τ = 0`, the inner integral is the Gamma density times the Gaussian measure of `s`
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with τ hτ0
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), Pi.mul_apply]
    rcases hτ0.lt_or_gt with hτ | hτ
    · rw [gammaPDF_of_neg hτ, zero_mul, zero_mul]
    · rw [gaussianReal_apply x₀ (by simpa using hτ)]

end ProbabilityTheory
