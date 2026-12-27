/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import LMLExplore.Analysis.SpecialFunctions.ExpIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.HalfStudentT.Basic
import TauCeti.MeasureTheory.Measure.Mixture.Basic

/-!
# The horseshoe law

The horseshoe law of scale `τ` is the mixture of the Gaussian laws `𝒩(0, τ² l²)` over the
half-Cauchy law of scale `1` of `l` [CPS10]. For `τ ≠ 0`, its density at `x ≠ 0` is
`c / |τ| * exp w * E₁(w)`, with `w = x² / (2 τ²)`, `c = (2 π³)^(-1/2)` and `E₁` the exponential
integral `Real.expIntegralE1`. The density is of the order of `x⁻²` at infinity.

## Main definitions

* `ProbabilityTheory.horseshoeMeasure τ`: the horseshoe law of scale `τ`, a probability measure on
  `ℝ`.
* `ProbabilityTheory.horseshoePDFReal τ`, `ProbabilityTheory.horseshoePDF τ`: its density for
  `τ ≠ 0`, with values in `ℝ` and in `ℝ≥0∞`.

## Main statements

* `ProbabilityTheory.horseshoeMeasure_map_const_mul`: the image of the horseshoe law of scale `τ` by
  the multiplication by `c` is the horseshoe law of scale `c * τ`.
* `ProbabilityTheory.horseshoeMeasure_eq_withDensity`: for `τ ≠ 0`, the horseshoe law of scale `τ`
  has the density `horseshoePDF τ`.
* `ProbabilityTheory.le_horseshoePDFReal`, `ProbabilityTheory.horseshoePDFReal_le`: the bounds
  `2 c |τ| / (x² + 2 τ²) ≤ h(x) ≤ 2 c |τ| / x²` on the density `h` at `x ≠ 0`, which are
  `2 c / (x² + 2) ≤ h(x) ≤ 2 c / x²` for the scale `1`.
* `ProbabilityTheory.hasDerivAt_horseshoePDFReal`: the derivative of the density at `x ≠ 0`.
* `ProbabilityTheory.antitoneOn_horseshoePDFReal`: the density is nonincreasing on `(0, ∞)`.
* `ProbabilityTheory.horseshoePDFReal_isEquivalent_div_sq`: the density is asymptotically
  equivalent to `2 c |τ| / x²` at infinity.
* `ProbabilityTheory.isRegularlyVarying_horseshoePDFReal`: for `τ ≠ 0`, the density is regularly
  varying of index `-2` at infinity.

## Implementation notes

The scale is any real number: the laws of scales `τ` and `-τ` are the same, and the law of scale `0`
is the point mass at `0`. For `τ = 0`, the density `horseshoePDFReal 0` is `0`.

This file is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Horseshoe.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [CPS10] C. M. Carvalho, N. G. Polson and J. G. Scott, *The horseshoe estimator for sparse
  signals*, Biometrika 97 (2010).
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {τ x : ℝ}

/-! ### The law -/

/-- The **horseshoe law** of scale `τ` [CPS10]: the mixture of the Gaussian laws `𝒩(0, (τ l)²)` over
the half-Cauchy law of scale `1` of `l`. -/
noncomputable def horseshoeMeasure (τ : ℝ) : Measure ℝ :=
  (fun l : ℝ ↦ gaussianReal 0 ((τ * l) ^ 2).toNNReal) ∘ₘ halfCauchyMeasure 1

/-- The horseshoe law as a mixture of Gaussian laws over the half-Cauchy law of scale `1`. -/
lemma horseshoeMeasure_def (τ : ℝ) :
    horseshoeMeasure τ =
      (fun l : ℝ ↦ gaussianReal 0 ((τ * l) ^ 2).toNNReal) ∘ₘ halfCauchyMeasure 1 := (rfl)

/-- The horseshoe law is a probability measure. -/
instance isProbabilityMeasure_horseshoeMeasure (τ : ℝ) :
    IsProbabilityMeasure (horseshoeMeasure τ) := by
  have := isProbabilityMeasure_halfStudentTMeasure one_pos one_pos
  rw [horseshoeMeasure_def]
  exact isProbabilityMeasure_bind (by fun_prop) (ae_of_all _ fun _ ↦ inferInstance)

/-- The horseshoe law of scale `0` is the point mass at `0`. -/
@[simp]
lemma horseshoeMeasure_zero_scale : horseshoeMeasure 0 = Measure.dirac 0 := by
  have := isProbabilityMeasure_halfStudentTMeasure one_pos one_pos
  simp [horseshoeMeasure_def]

/-- The image of the horseshoe law of scale `τ` by the multiplication by `c` is the horseshoe law of
scale `c * τ`. -/
lemma horseshoeMeasure_map_const_mul (c τ : ℝ) :
    (horseshoeMeasure τ).map (c * ·) = horseshoeMeasure (c * τ) := by
  rw [horseshoeMeasure_def, horseshoeMeasure_def, Measure.map_bind (by fun_prop) (by fun_prop)]
  congr 1 with l : 1
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [mul_pow, mul_assoc, sq_nonneg, mul_nonneg]

/-- The horseshoe laws of scales `-τ` and `τ` are the same. -/
@[simp]
lemma horseshoeMeasure_neg_scale (τ : ℝ) : horseshoeMeasure (-τ) = horseshoeMeasure τ := by
  simp [horseshoeMeasure_def]

/-- The horseshoe law is symmetric. -/
instance isNegInvariant_horseshoeMeasure (τ : ℝ) : (horseshoeMeasure τ).IsNegInvariant := by
  refine ⟨?_⟩
  simpa [Measure.neg_def] using horseshoeMeasure_map_const_mul (-1) τ

/-! ### The density -/

/-- The real-valued density of the horseshoe law of scale `τ ≠ 0`: at `x`, it is
`(2 π³)^(-1/2) / |τ| * exp w * E₁(w)` with `w = x² / (2 τ²)`. At `x = 0`, where the integral `E₁`
diverges, the value is `0`. -/
noncomputable def horseshoePDFReal (τ x : ℝ) : ℝ :=
  (√(2 * π ^ 3))⁻¹ / |τ| * (rexp (x ^ 2 / (2 * τ ^ 2)) * expIntegralE1 (x ^ 2 / (2 * τ ^ 2)))

/-- The formula for the real-valued density of the horseshoe law. -/
lemma horseshoePDFReal_def (τ x : ℝ) :
    horseshoePDFReal τ x = (√(2 * π ^ 3))⁻¹ / |τ| *
      (rexp (x ^ 2 / (2 * τ ^ 2)) * expIntegralE1 (x ^ 2 / (2 * τ ^ 2))) := (rfl)

/-- The density of the horseshoe law of scale `τ ≠ 0`, with values in `ℝ≥0∞`. -/
noncomputable def horseshoePDF (τ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (horseshoePDFReal τ x)

/-- The `ℝ≥0∞`-valued density of the horseshoe law is the image of the real-valued one by
`ENNReal.ofReal`. -/
lemma horseshoePDF_def (τ x : ℝ) : horseshoePDF τ x = ENNReal.ofReal (horseshoePDFReal τ x) := (rfl)

/-- For the scale `0`, the real-valued density is `0`. -/
@[simp]
lemma horseshoePDFReal_zero_scale : horseshoePDFReal 0 = 0 := by
  ext x
  simp [horseshoePDFReal_def]

/-- For the scale `0`, the `ℝ≥0∞`-valued density is `0`. -/
@[simp]
lemma horseshoePDF_zero_scale : horseshoePDF 0 = 0 := by
  ext x
  simp [horseshoePDF_def]

/-- The value of the real-valued density at `0` is `0`. -/
@[simp]
lemma horseshoePDFReal_apply_zero (τ : ℝ) : horseshoePDFReal τ 0 = 0 := by
  simp [horseshoePDFReal_def]

/-- The real-valued density of the horseshoe law is measurable. -/
@[fun_prop]
lemma measurable_horseshoePDFReal (τ : ℝ) : Measurable (horseshoePDFReal τ) := by
  simp_rw [funext (horseshoePDFReal_def τ)]
  fun_prop

/-- The `ℝ≥0∞`-valued density of the horseshoe law is measurable. -/
@[fun_prop]
lemma measurable_horseshoePDF (τ : ℝ) : Measurable (horseshoePDF τ) := by
  simp_rw [funext (horseshoePDF_def τ)]
  fun_prop

/-- The density of the horseshoe law is nonnegative. -/
lemma horseshoePDFReal_nonneg (τ x : ℝ) : 0 ≤ horseshoePDFReal τ x := by
  have := expIntegralE1_nonneg (x ^ 2 / (2 * τ ^ 2))
  rw [horseshoePDFReal_def]
  positivity

/-- For `τ ≠ 0`, the density of the horseshoe law of scale `τ` is positive outside of `0`. -/
lemma horseshoePDFReal_pos (hτ : τ ≠ 0) (hx : x ≠ 0) : 0 < horseshoePDFReal τ x := by
  have := expIntegralE1_pos_iff.2 (by positivity : 0 < x ^ 2 / (2 * τ ^ 2))
  rw [horseshoePDFReal_def]
  positivity

/-- The real-valued density of the horseshoe law is the image of the `ℝ≥0∞`-valued one by
`ENNReal.toReal`. -/
@[simp]
lemma toReal_horseshoePDF (τ x : ℝ) : (horseshoePDF τ x).toReal = horseshoePDFReal τ x := by
  rw [horseshoePDF_def, ENNReal.toReal_ofReal (horseshoePDFReal_nonneg τ x)]

/-- The density of the horseshoe law is an even function. -/
lemma even_horseshoePDFReal (τ : ℝ) : (horseshoePDFReal τ).Even := fun x ↦ by
  simp [horseshoePDFReal_def]

/-- The product of the density of the half-Cauchy law of scale `1` at `l > 0` and of the density of
the Gaussian law `𝒩(0, (τ l)²)` at `x`. -/
private lemma halfStudentTPDFReal_mul_gaussianPDFReal (τ x : ℝ) {l : ℝ} (hl : 0 < l) :
    halfStudentTPDFReal 1 1 l * gaussianPDFReal 0 ((τ * l) ^ 2).toNNReal x =
      2 * ((√(2 * π ^ 3))⁻¹ / |τ|) *
        (rexp (-(x ^ 2 / (2 * τ ^ 2) / l ^ 2)) / (l * (l ^ 2 + 1))) := by
  have h1 : √(2 * π ^ 3) = π * √(2 * π) := by
    rw [show 2 * π ^ 3 = π ^ 2 * (2 * π) by ring, sqrt_mul (by positivity), sqrt_sq pi_pos.le]
  have h2 : √(2 * π * (τ * l) ^ 2) = √(2 * π) * (|τ| * l) := by
    rw [sqrt_mul (by positivity), sqrt_sq_eq_abs, abs_mul, abs_of_pos hl]
  have h3 : -(x - 0) ^ 2 / (2 * (τ * l) ^ 2) = -(x ^ 2 / (2 * τ ^ 2) / l ^ 2) := by
    rw [sub_zero, mul_pow, ← mul_assoc, neg_div, div_div]
  rw [halfStudentTPDFReal_of_pos one_pos hl, studentTPDFReal_one, cauchyPDFReal_def]
  rw [gaussianPDFReal, coe_toNNReal _ (sq_nonneg _), h1, h2, h3]
  simp only [NNReal.coe_one, sub_zero, div_one, one_pow]
  field_simp

/-- The density of the horseshoe law of scale `τ` at `x ≠ 0` is the mixture of the densities at `x`
of the Gaussian laws `𝒩(0, (τ l)²)` over the half-Cauchy law of scale `1` of `l`. For `τ = 0` both
sides are `0`. -/
lemma lintegral_gaussianPDF_halfCauchyMeasure (τ : ℝ) (hx : x ≠ 0) :
    ∫⁻ l, gaussianPDF 0 ((τ * l) ^ 2).toNNReal x ∂halfCauchyMeasure 1 = horseshoePDF τ x := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  let F : ℝ → ℝ := fun l ↦ 2 * ((√(2 * π ^ 3))⁻¹ / |τ|) *
    (rexp (-(x ^ 2 / (2 * τ ^ 2) / l ^ 2)) / (l * (l ^ 2 + 1)))
  have hF : ∫ l in Ioi 0, F l = horseshoePDFReal τ x := by
    rw [integral_const_mul, integral_exp_neg_div_sq_div (by positivity), horseshoePDFReal_def]
    ring
  have hF_int : IntegrableOn F (Ioi 0) :=
    .of_integral_ne_zero (hF.trans_ne (horseshoePDFReal_pos hτ hx).ne')
  have hF_nonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have : 0 < l := mem_Ioi.1 hl
    positivity
  calc ∫⁻ l, gaussianPDF 0 ((τ * l) ^ 2).toNNReal x ∂halfCauchyMeasure 1
      = ∫⁻ l, halfStudentTPDF 1 1 l * gaussianPDF 0 ((τ * l) ^ 2).toNNReal x := by
        rw [halfCauchyMeasure, halfStudentTMeasure_eq_withDensity,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_halfStudentTPDF 1 1) (by fun_prop)]
        simp only [Pi.mul_apply]
    _ = ∫⁻ l in Ioi 0, ENNReal.ofReal (F l) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun l ↦ ?_
        by_cases hl : 0 < l
        · rw [indicator_of_mem (mem_Ioi.2 hl), halfStudentTPDF_eq_ofReal, gaussianPDF,
            ← ENNReal.ofReal_mul (halfStudentTPDFReal_nonneg 1 1 l)]
          exact congrArg ENNReal.ofReal (halfStudentTPDFReal_mul_gaussianPDFReal τ x hl)
        · rw [indicator_of_notMem (by simpa using hl), halfStudentTPDF_of_not_pos (by tauto),
            zero_mul]
    _ = horseshoePDF τ x := by
        rw [← ofReal_integral_eq_lintegral_ofReal hF_int hF_nonneg, hF, horseshoePDF_def]

/-- For `τ ≠ 0`, the horseshoe law of scale `τ` has the density `horseshoePDF τ` [CPS10]. -/
theorem horseshoeMeasure_eq_withDensity (hτ : τ ≠ 0) :
    horseshoeMeasure τ = volume.withDensity (horseshoePDF τ) := by
  have := isProbabilityMeasure_halfStudentTMeasure one_pos one_pos
  rw [horseshoeMeasure_def, Measure.bind_eq_withDensity_of_ae_eq (halfCauchyMeasure 1) volume
    (f := fun l ↦ gaussianPDF 0 ((τ * l) ^ 2).toNNReal) (by fun_prop)]
  · refine withDensity_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with x hx
    exact lintegral_gaussianPDF_halfCauchyMeasure τ hx
  · filter_upwards [ae_pos_halfStudentTMeasure 1 1] with l hl
    exact gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 (by positivity)).ne'

/-- For `τ ≠ 0`, the horseshoe law has no atom. -/
lemma nullSingletonClass_horseshoeMeasure (hτ : τ ≠ 0) :
    NullSingletonClass (horseshoeMeasure τ) := by
  rw [horseshoeMeasure_eq_withDensity hτ]
  infer_instance

/-- For `τ ≠ 0`, the `ℝ≥0∞`-valued density of the horseshoe law has the integral `1`. -/
@[simp]
lemma lintegral_horseshoePDF_eq_one (hτ : τ ≠ 0) : ∫⁻ x, horseshoePDF τ x = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← horseshoeMeasure_eq_withDensity hτ, measure_univ]

/-- For `τ ≠ 0`, the real-valued density of the horseshoe law has the integral `1`. -/
lemma integral_horseshoePDFReal_eq_one (hτ : τ ≠ 0) : ∫ x, horseshoePDFReal τ x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (horseshoePDFReal_nonneg τ)) (by fun_prop)]
  simp [← horseshoePDF_def, lintegral_horseshoePDF_eq_one hτ]

/-! ### Bounds on the density -/

/-- The density of the horseshoe law of scale `τ` is at most `2 c |τ| / x²`, with
`c = (2 π³)^(-1/2)`. At `x = 0` both sides are `0`. -/
lemma horseshoePDFReal_le (τ x : ℝ) :
    horseshoePDFReal τ x ≤ 2 * (√(2 * π ^ 3))⁻¹ * |τ| / x ^ 2 := by
  calc horseshoePDFReal τ x
      ≤ (√(2 * π ^ 3))⁻¹ / |τ| * (1 / (x ^ 2 / (2 * τ ^ 2))) := by
        rw [horseshoePDFReal_def]
        gcongr
        exact exp_mul_expIntegralE1_le_one_div (by positivity)
    _ = _ := by
        rw [← sq_abs τ]
        field_simp

/-- The density of the horseshoe law of scale `τ` at `x ≠ 0` is at least `2 c |τ| / (x² + 2 τ²)`,
with `c = (2 π³)^(-1/2)`. -/
lemma le_horseshoePDFReal (τ : ℝ) (hx : x ≠ 0) :
    2 * (√(2 * π ^ 3))⁻¹ * |τ| / (x ^ 2 + 2 * τ ^ 2) ≤ horseshoePDFReal τ x := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  calc 2 * (√(2 * π ^ 3))⁻¹ * |τ| / (x ^ 2 + 2 * τ ^ 2)
      = (√(2 * π ^ 3))⁻¹ / |τ| * (1 / (x ^ 2 / (2 * τ ^ 2) + 1)) := by
        rw [← sq_abs τ]
        field_simp
    _ ≤ _ := by
        rw [horseshoePDFReal_def]
        gcongr
        exact one_div_add_one_le_exp_mul_expIntegralE1 (by positivity)

/-! ### The derivative of the density -/

/-- The derivative of the density `h` of the horseshoe law of scale `τ` at `x ≠ 0` is
`x h(x) / τ² - 2 c / (|τ| x)`, with `c = (2 π³)^(-1/2)`. -/
lemma hasDerivAt_horseshoePDFReal (τ : ℝ) (hx : x ≠ 0) :
    HasDerivAt (horseshoePDFReal τ)
      (x * horseshoePDFReal τ x / τ ^ 2 - 2 * (√(2 * π ^ 3))⁻¹ / (|τ| * x)) x := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simpa [Pi.zero_def] using hasDerivAt_const x (0 : ℝ)
  have hw : 0 < x ^ 2 / (2 * τ ^ 2) := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * τ ^ 2)) (x / τ ^ 2) x :=
    ((hasDerivAt_pow 2 x).div_const (2 * τ ^ 2)).congr_deriv (by field_simp; simp)
  have h := (hsq.exp.mul ((hasDerivAt_expIntegralE1 hw).comp x hsq)).const_mul
    ((√(2 * π ^ 3))⁻¹ / |τ|)
  refine h.congr_deriv ?_
  simp only [horseshoePDFReal_def, Function.comp_apply, Real.exp_neg]
  field_simp
  ring

/-- The derivative of the density of the horseshoe law is nonpositive on `(0, ∞)`. -/
lemma deriv_horseshoePDFReal_nonpos (τ : ℝ) (hx : 0 < x) : deriv (horseshoePDFReal τ) x ≤ 0 := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  rw [(hasDerivAt_horseshoePDFReal τ hx.ne').deriv, sub_nonpos]
  calc x * horseshoePDFReal τ x / τ ^ 2
      ≤ x * (2 * (√(2 * π ^ 3))⁻¹ * |τ| / x ^ 2) / τ ^ 2 := by
        gcongr
        exact horseshoePDFReal_le τ x
    _ = 2 * (√(2 * π ^ 3))⁻¹ / (|τ| * x) := by
        rw [← sq_abs τ]
        field_simp

/-- The density of the horseshoe law is nonincreasing on `(0, ∞)`. -/
lemma antitoneOn_horseshoePDFReal (τ : ℝ) : AntitoneOn (horseshoePDFReal τ) (Ioi 0) := by
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : DifferentiableAt ℝ (horseshoePDFReal τ) x :=
    (hasDerivAt_horseshoePDFReal τ (mem_Ioi.1 hx).ne').differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · exact fun x hx ↦ (hd x (interior_subset hx)).differentiableWithinAt
  · exact fun x hx ↦ deriv_horseshoePDFReal_nonpos τ (interior_subset hx)

/-! ### Regular variation -/

/-- The density of the horseshoe law of scale `τ` is asymptotically equivalent to `2 c |τ| / x²` at
infinity, with `c = (2 π³)^(-1/2)`. -/
lemma horseshoePDFReal_isEquivalent_div_sq (τ : ℝ) :
    horseshoePDFReal τ ~[atTop] fun x ↦ 2 * (√(2 * π ^ 3))⁻¹ * |τ| / x ^ 2 := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simpa [Pi.zero_def] using IsEquivalent.refl
  have hw : Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * τ ^ 2)) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
  have h := (IsEquivalent.refl
    (u := fun x ↦ (√(2 * π ^ 3))⁻¹ / |τ| * rexp (x ^ 2 / (2 * τ ^ 2)))).mul
      (expIntegralE1_isEquivalent_exp_neg_div.comp_tendsto hw)
  refine (h.congr_left (.of_forall fun x ↦ ?_)).congr_right ?_
  · simp [horseshoePDFReal_def, mul_assoc]
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.mul_apply, Function.comp_apply, Real.exp_neg]
  rw [← sq_abs τ]
  field_simp

/-- For `τ ≠ 0`, the density of the horseshoe law of scale `τ` is regularly varying of index `-2` at
infinity. -/
theorem isRegularlyVarying_horseshoePDFReal (hτ : τ ≠ 0) :
    IsRegularlyVarying (horseshoePDFReal τ) (-2) atTop := by
  have hc : 0 < 2 * (√(2 * π ^ 3))⁻¹ * |τ| := by positivity
  refine ((isRegularlyVarying_rpow (-2) (eventually_gt_atTop 0)).const_mul hc).of_isEquivalent
    (measurable_horseshoePDFReal τ) ((horseshoePDFReal_isEquivalent_div_sq τ).congr_right ?_)
    fun t ht ↦ tendsto_id.const_mul_atTop ht
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [rpow_neg hx.le, rpow_two, div_eq_mul_inv]

end ProbabilityTheory
