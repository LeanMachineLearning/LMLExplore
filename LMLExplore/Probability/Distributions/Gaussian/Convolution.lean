/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import LMLExplore.Analysis.Convex.Deriv
import LMLExplore.Probability.Distributions.Gaussian.LogConcave
import LMLExplore.Probability.Kernel.Posterior
import Mathlib.Probability.Moments.Tilted
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Convolution of a real measure with a Gaussian law, and Tweedie's formula

Let `θ` be a real parameter with a prior `π`, a measure on `ℝ` that may have infinite mass, and let
`x` be an observation of law `𝒩(θ, v)` given `θ`, with `v ≠ 0`. The *marginal density* of the
observation is `f x = ∫⁻ θ, gaussianPDF θ v x ∂π`. The assumption on the prior is that `f` is
finite. This holds for every finite measure (`lintegral_gaussianPDF_mean_ne_top`), and `f` is finite
at every point if it is finite almost everywhere (`lintegral_gaussianPDF_mean_ne_top_of_ae`). Then
`f` is the density of `π ∗ 𝒩(0, v)`, its real version `f x = ∫ θ, gaussianPDFReal θ v x ∂π`
(`gaussianConvPDFReal π v`) is smooth, and it is positive if `π ≠ 0`. The law of `θ` given `x`
(`gaussianPosterior π v x`) has the density `θ ↦ gaussianPDFReal θ v x / f x` with respect to `π`.
Its mean and its variance are functions of the density `f` alone, in which `π` does not appear: this
is **Tweedie's formula** [Efr11], for `π ≠ 0`:

`𝔼[θ | x] = x + v (log f)'(x)` and `Var[θ | x] = v + v² (log f)''(x)`.

Hence `f` is log-concave if and only if the posterior variance is at most `v` at every `x`: the
observation then never leaves more uncertainty on `θ` than its own variance. This is the case when
`π` is log-concave, by the Prékopa–Leindler inequality, and when `π` is a finite measure carried by
an interval of length at most `2 √v`, since the posterior laws are carried by the same interval. The
marginal density of the convolution of a log-concave measure and of a measure with a log-concave
marginal density is log-concave.

## Main definitions

* `ProbabilityTheory.gaussianConvPDFReal π v`: the density `x ↦ ∫ θ, gaussianPDFReal θ v x ∂π`.
* `ProbabilityTheory.gaussianPosterior π v`: the kernel that gives the posterior law of the
  parameter for each observation `x`, the tilt of `π` by `θ ↦ -(x - θ) ^ 2 / (2 v)`.

## Main statements

For a measure `π` on `ℝ` and `v : ℝ≥0`, such that the marginal density is finite at every point:

* `ProbabilityTheory.conv_gaussianReal_eq_withDensity`: `gaussianConvPDFReal π v` is the density of
  `π ∗ gaussianReal 0 v` with respect to Lebesgue measure, for `v ≠ 0`.
* `ProbabilityTheory.gaussianConvPDFReal_pos`, `ProbabilityTheory.contDiff_gaussianConvPDFReal`:
  this function is positive everywhere for `v ≠ 0` and `π ≠ 0`, and it is of class `C^n` for every
  `n`, `n = ω` included: it is analytic. For `v = 0` it is the zero function.
* `ProbabilityTheory.measureReal_Icc_mul_gaussianPDFReal_le`: `gaussianConvPDFReal π v x` is at
  least the mass that `π` gives to `[-K, K]` times the density of `𝒩(0, v)` at `|x| + K`.
* `ProbabilityTheory.gaussianConvPDFReal_gaussianReal`: for `v ≠ 0` and `π = gaussianReal m u`, it
  is the density of `gaussianReal m (u + v)`, at every point.
* `ProbabilityTheory.gaussianPosterior_ae_eq_posterior`: for `v ≠ 0`, a finite measure `π` and a
  finite kernel `κ` with `κ θ = gaussianReal θ v` for `π`-almost every `θ`, `gaussianPosterior π v`
  is equal to Mathlib's posterior `κ†π` at almost every observation, for the law `κ ∘ₘ π` of the
  observation, which is `π ∗ gaussianReal 0 v` (`ProbabilityTheory.comp_eq_conv_gaussianReal`).
* `ProbabilityTheory.integral_id_gaussianPosterior`,
  `ProbabilityTheory.variance_id_gaussianPosterior`: **Tweedie's formula** for the mean and the
  variance of the posterior law, at every `x`, for `v ≠ 0` and `π ≠ 0`.
* `ProbabilityTheory.logConcave_lintegral_gaussianPDF_mean_iff_variance_le`: for `v ≠ 0`, the
  marginal density is log-concave if and only if the posterior variance is at most `v` at every `x`.
* `ProbabilityTheory.variance_id_gaussianPosterior_le_of_hasPrekopaLeindler`: when `π` has the
  Prékopa–Leindler property at every weight and `v ≠ 0`, the posterior variance is at most `v` at
  every `x`.

Without this assumption on the marginal density:

* `ProbabilityTheory.variance_id_gaussianPosterior_le_sq_of_ae_mem_Icc`: when `π` is carried by the
  interval `[a, b]`, the posterior variance is at most `((b - a) / 2) ^ 2` at every `x`.
* `ProbabilityTheory.logConcave_lintegral_gaussianPDF_mean`: when `π` has the Prékopa–Leindler
  property at every weight, its marginal density is log-concave.
* `ProbabilityTheory.logConcave_lintegral_gaussianPDF_mean_of_ae_mem_Icc`: the marginal density of a
  finite measure carried by an interval of length at most `2 √v` is log-concave.
* `ProbabilityTheory.logConcave_lintegral_gaussianPDF_mean_conv`: when `π` has the Prékopa–Leindler
  property at every weight and the s-finite measure `π'` has a log-concave marginal density, the
  marginal density of `π ∗ π'` is log-concave.

## Implementation notes

**The posterior law.** Mathlib's `ProbabilityTheory.posterior` is defined for finite measures, up to
a null set of observations, so that a formula for its mean at a given `x` has no meaning.
`gaussianPosterior` is the version of the posterior given by Bayes' formula at every `x`, and the
statements at every `x` are about it. `gaussianPosterior_ae_eq_posterior` transfers them to `κ†π`
for almost every observation; since the density is positive, these are the observations outside of a
Lebesgue-null set. The definition is an exponential tilt, `MeasureTheory.Measure.tilted`, so that
the posterior laws are the exponential family generated by the posterior law at `0`, with the
parameter `x / v` (`gaussianPosterior_eq_tilted`). The density `f` is, up to a Gaussian factor, the
moment generating function of this law at `x / v` (`gaussianConvPDFReal_eq_mul_mgf`), and Mathlib's
analyticity of moment generating functions and derivatives of cumulant generating functions give the
smoothness of `f` and the two formulas.

**Log-concavity.** Log-concavity is stated for the marginal density
`x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π` with values in `ℝ≥0∞`, which needs no assumption on `π`. Where it
is finite, it is equal to `gaussianConvPDFReal π v x` (`ofReal_gaussianConvPDFReal`). The hypothesis
that `π` is log-concave is Tau Ceti's `MeasureTheory.Measure.HasPrekopaLeindler`, at every weight in
`[0, 1]`. It holds for the measures with a log-concave density with respect to Lebesgue measure, by
`TauCeti.Real.hasPrekopaLeindler_volume` and `MeasureTheory.Measure.HasPrekopaLeindler.withDensity`,
and for the Dirac masses (`MeasureTheory.Measure.hasPrekopaLeindler_dirac`), which have no density.

The density of the observation is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/Marginal.lean`, and the marginal
densities of the measures of infinite mass, of the measures carried by an interval and of the
convolutions from `EValuesResearch/Results/ExtendedVille/Marginal.lean` and
`EValuesResearch/Results/ExtendedVille/PosteriorVariance.lean`, in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [Efr11] B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. 106 (2011).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {π π' : Measure ℝ} {v : ℝ≥0} {κ : Kernel ℝ ℝ} {x : ℝ}

/-! ### The density of the convolution -/

/-- The density at `x` of the convolution of the measure `π` with the Gaussian law of mean `0` and
variance `v`: the integral over `θ` of the density at `x` of the Gaussian law of mean `θ`. It is the
density for `v ≠ 0` and a measure `π` whose marginal density `x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π` is
finite almost everywhere, for instance a finite measure (`conv_gaussianReal_eq_withDensity`). -/
noncomputable def gaussianConvPDFReal (π : Measure ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ θ, gaussianPDFReal θ v x ∂π

/-- The defining formula of `gaussianConvPDFReal`. -/
lemma gaussianConvPDFReal_def (π : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianConvPDFReal π v x = ∫ θ, gaussianPDFReal θ v x ∂π := (rfl)

/-- For the variance `0`, `gaussianConvPDFReal π 0` is the zero function, as `gaussianPDFReal θ 0`
is. -/
@[simp]
lemma gaussianConvPDFReal_zero_var (π : Measure ℝ) (x : ℝ) : gaussianConvPDFReal π 0 x = 0 := by
  simp [gaussianConvPDFReal_def]

/-- The density `gaussianConvPDFReal` of the zero measure is zero. -/
@[simp]
lemma gaussianConvPDFReal_zero_measure (v : ℝ≥0) (x : ℝ) : gaussianConvPDFReal 0 v x = 0 := by
  simp [gaussianConvPDFReal_def]

/-- For a Dirac mass at `θ`, `gaussianConvPDFReal` is the Gaussian density of mean `θ`. -/
@[simp]
lemma gaussianConvPDFReal_dirac (θ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianConvPDFReal (Measure.dirac θ) v x = gaussianPDFReal θ v x := by
  rw [gaussianConvPDFReal_def, integral_dirac]

/-- For the multiple of a measure by `c : ℝ≥0∞`, `gaussianConvPDFReal` is multiplied by `c.toReal`,
which is `0` for `c = ∞`. -/
@[simp]
lemma gaussianConvPDFReal_smul_measure (c : ℝ≥0∞) (π : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianConvPDFReal (c • π) v x = c.toReal * gaussianConvPDFReal π v x := by
  simp [gaussianConvPDFReal_def, integral_smul_measure]

/-- The density `gaussianConvPDFReal π v` is nonnegative. -/
lemma gaussianConvPDFReal_nonneg (π : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    0 ≤ gaussianConvPDFReal π v x := by
  rw [gaussianConvPDFReal_def]
  exact integral_nonneg fun θ ↦ gaussianPDFReal_nonneg θ v x

/-- The likelihood `θ ↦ exp (-(x - θ) ^ 2 / (2 v))` of a Gaussian observation is integrable for
every finite measure. -/
lemma integrable_exp_neg_sub_sq_div (π : Measure ℝ) [IsFiniteMeasure π] (v : ℝ≥0) (x : ℝ) :
    Integrable (fun θ ↦ Real.exp (-(x - θ) ^ 2 / (2 * v))) π :=
  .of_bound (by fun_prop) 1 <| .of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- The Gaussian density at a point `x` is, as a function of the mean, integrable for every finite
measure. -/
lemma integrable_gaussianPDFReal_mean (π : Measure ℝ) [IsFiniteMeasure π] (v : ℝ≥0) (x : ℝ) :
    Integrable (fun θ ↦ gaussianPDFReal θ v x) π := by
  simpa only [gaussianPDFReal_def] using (integrable_exp_neg_sub_sq_div π v x).const_mul _

/-- The Gaussian density at `x` is an integrable function of the mean if and only if its lower
integral, the marginal density at `x`, is finite. -/
lemma integrable_gaussianPDFReal_mean_iff :
    Integrable (fun θ ↦ gaussianPDFReal θ v x) π ↔ ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞ := by
  simp only [gaussianPDF_def]
  exact (lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun θ ↦ gaussianPDFReal_nonneg θ v x)).symm

/-- For `v ≠ 0`, the likelihood `θ ↦ exp (-(x - θ) ^ 2 / (2 v))` of a Gaussian observation `x` is
integrable if and only if the marginal density at `x` is finite. -/
lemma integrable_exp_neg_sub_sq_div_iff (hv : v ≠ 0) :
    Integrable (fun θ ↦ Real.exp (-(x - θ) ^ 2 / (2 * v))) π ↔
      ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞ := by
  have hc : IsUnit (√(2 * Real.pi * v))⁻¹ := IsUnit.mk0 _ (by positivity)
  simp_rw [← integrable_gaussianPDFReal_mean_iff, gaussianPDFReal_def]
  exact (integrable_const_mul_iff hc _).symm

/-- The marginal density of a finite measure is finite at every point. -/
lemma lintegral_gaussianPDF_mean_ne_top (π : Measure ℝ) [IsFiniteMeasure π] (v : ℝ≥0) (x : ℝ) :
    ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞ :=
  integrable_gaussianPDFReal_mean_iff.1 (integrable_gaussianPDFReal_mean π v x)

/-- If the marginal density at `x` is finite for the variance `v`, then it is finite for every
variance `w ≤ v`. -/
lemma lintegral_gaussianPDF_mean_ne_top_of_le {w : ℝ≥0} (hwv : w ≤ v)
    (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) : ∫⁻ θ, gaussianPDF θ w x ∂π ≠ ∞ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv : v ≠ 0 := (hw.bot_lt.trans_le hwv).ne'
  rw [← integrable_exp_neg_sub_sq_div_iff hw]
  refine ((integrable_exp_neg_sub_sq_div_iff hv).2 hx).mono' (by fun_prop) (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), neg_div, neg_div]
  gcongr

/-- A marginal density that is finite almost everywhere is finite at every point. -/
lemma lintegral_gaussianPDF_mean_ne_top_of_ae (h : ∀ᵐ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ) :
    ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hd := Measure.dense_of_ae h
  obtain ⟨a, ha, hax⟩ := hd.exists_lt x
  obtain ⟨b, hb, hxb⟩ := hd.exists_gt x
  rw [mem_ofPred_eq, ← integrable_exp_neg_sub_sq_div_iff hv] at ha hb
  rw [← integrable_exp_neg_sub_sq_div_iff hv]
  -- for `a < x < b`, the likelihood of `x` is at most a combination of those of `a` and of `b`
  refine ((ha.const_mul (Real.exp (a ^ 2 / (2 * v)))).add
    (hb.const_mul (Real.exp (b ^ 2 / (2 * v))))).mono' (by fun_prop) (.of_forall fun θ ↦ ?_)
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply, ← Real.exp_add, ← add_div]
  rcases le_total 0 θ with hθ | hθ
  · refine le_add_of_nonneg_of_le (Real.exp_nonneg _) ?_
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hxb.le hθ, sq_nonneg x]
  · refine le_add_of_le_of_nonneg ?_ (Real.exp_nonneg _)
    gcongr
    nlinarith [mul_le_mul_of_nonpos_right hax.le hθ, sq_nonneg x]

/-- A measure with a finite marginal density at some point, for a variance `v ≠ 0`, is s-finite. -/
lemma sfinite_of_lintegral_gaussianPDF_mean_ne_top (hv : v ≠ 0)
    (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) : SFinite π :=
  sfinite_of_absolutelyContinuous
    (absolutelyContinuous_tilted ((integrable_exp_neg_sub_sq_div_iff hv).2 hx))

/-- For `v ≠ 0` and a nonzero measure `π` with a finite marginal density at `x`, the function
`gaussianConvPDFReal π v` is positive at `x`. -/
lemma gaussianConvPDFReal_pos [NeZero π] (hv : v ≠ 0) (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) :
    0 < gaussianConvPDFReal π v x := by
  rw [gaussianConvPDFReal_def, integral_pos_iff_support_of_nonneg
    (fun θ ↦ gaussianPDFReal_nonneg θ v x) (integrable_gaussianPDFReal_mean_iff.2 hx),
    Function.support_eq_univ fun θ ↦ (gaussianPDFReal_pos θ v x hv).ne']
  exact NeZero.pos _

/-- Where the marginal density of `π` is finite, `gaussianConvPDFReal π v` is at least the mass that
`π` gives to `[-K, K]` times the density of `𝒩(0, v)` at `|x| + K`. -/
lemma measureReal_Icc_mul_gaussianPDFReal_le (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (K : ℝ) :
    π.real (Icc (-K) K) * gaussianPDFReal 0 v (|x| + K) ≤ gaussianConvPDFReal π v x := by
  by_cases hK : π (Icc (-K) K) = ∞
  · simp [measureReal_def, hK, gaussianConvPDFReal_nonneg]
  have hint := integrable_gaussianPDFReal_mean_iff.2 hx
  rw [gaussianConvPDFReal_def, ← smul_eq_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (-K) K) hint
    (.of_forall fun θ ↦ gaussianPDFReal_nonneg θ v x))
  refine setIntegral_ge_of_const_le measurableSet_Icc hK (fun θ hθ ↦ ?_) hint.integrableOn
  have h : |x - θ| ≤ |x| + K := (abs_sub _ _).trans (by gcongr; exact abs_le.2 hθ)
  simp only [gaussianPDFReal_def, sub_zero]
  rw [← sq_abs (x - θ)]
  gcongr

/-- Where the marginal density of `π` is finite, it is equal to `gaussianConvPDFReal π v`. -/
lemma ofReal_gaussianConvPDFReal (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) :
    ENNReal.ofReal (gaussianConvPDFReal π v x) = ∫⁻ θ, gaussianPDF θ v x ∂π := by
  simp only [gaussianConvPDFReal_def, gaussianPDF_def]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_mean_iff.2 hx)
    (.of_forall fun θ ↦ gaussianPDFReal_nonneg θ v x)

/-- For a sum of two measures whose marginal densities are finite at `x`, `gaussianConvPDFReal` is
at `x` the sum of the two functions. -/
lemma gaussianConvPDFReal_add_measure (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞)
    (hx' : ∫⁻ θ, gaussianPDF θ v x ∂π' ≠ ∞) :
    gaussianConvPDFReal (π + π') v x =
      gaussianConvPDFReal π v x + gaussianConvPDFReal π' v x := by
  simp_rw [gaussianConvPDFReal_def]
  exact integral_add_measure (integrable_gaussianPDFReal_mean_iff.2 hx)
    (integrable_gaussianPDFReal_mean_iff.2 hx')

/-- The marginal density of a convolution `π ∗ π'` is the integral over `π` of the translates of the
marginal density of `π'`. -/
lemma lintegral_gaussianPDF_mean_conv (π π' : Measure ℝ) [SFinite π'] (v : ℝ≥0) (x : ℝ) :
    ∫⁻ θ, gaussianPDF θ v x ∂(π ∗ π') = ∫⁻ θ, ∫⁻ θ', gaussianPDF θ' v (x - θ) ∂π' ∂π := by
  rw [Measure.lintegral_conv (by fun_prop)]
  refine lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ ?_
  simp only [gaussianPDF_def, gaussianPDFReal_sub]
  ring_nf

/-- If the observation has the law `𝒩(θ, v)` given `θ`, for `π`-almost every `θ`, then its law is
the convolution `π ∗ 𝒩(0, v)`. -/
theorem comp_eq_conv_gaussianReal (hκ : ∀ᵐ θ ∂π, κ θ = gaussianReal θ v) :
    κ ∘ₘ π = π ∗ gaussianReal 0 v := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind κ.aemeasurable hf.aemeasurable, Measure.lintegral_conv hf]
  refine lintegral_congr_ae (hκ.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [hθ, ← lintegral_map hf (measurable_const_add θ), gaussianReal_map_const_add, zero_add]

/-- **The density of a convolution with a Gaussian law**: for `v ≠ 0` and a measure `π` whose
marginal density is finite almost everywhere, `π ∗ 𝒩(0, v)` has the density
`gaussianConvPDFReal π v` with respect to Lebesgue measure. -/
theorem conv_gaussianReal_eq_withDensity (hv : v ≠ 0)
    (hπ : ∀ᵐ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) :
    π ∗ gaussianReal 0 v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianConvPDFReal π v x) := by
  obtain ⟨x, hx⟩ := hπ.exists
  have := sfinite_of_lintegral_gaussianPDF_mean_ne_top hv hx
  let κ : Kernel ℝ ℝ :=
    ⟨fun θ ↦ gaussianReal θ v, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
  rw [← comp_eq_conv_gaussianReal (κ := κ) (.of_forall fun _ ↦ rfl),
    comp_eq_withDensity_lintegral (p := fun θ x ↦ gaussianPDF θ v x) (by fun_prop)
      (.of_forall fun θ ↦ gaussianReal_of_var_ne_zero θ hv)]
  exact withDensity_congr_ae (hπ.mono fun x hx ↦ (ofReal_gaussianConvPDFReal hx).symm)

/-! ### The posterior law -/

/-- The posterior law of a parameter `θ` of prior `π`, possibly of infinite mass, given an
observation `x` of law `𝒩(θ, v)`: for `v ≠ 0` and a nonzero measure `π` with a finite marginal
density at `x`, the probability measure whose density with respect to `π` is proportional to
`exp (-(x - θ) ^ 2 / (2 v))`. It is defined at every `x`, it is the zero measure where the marginal
density is infinite, and for a finite measure `π` and `v ≠ 0` it is equal to Mathlib's posterior at
almost every observation (`gaussianPosterior_ae_eq_posterior`). -/
noncomputable def gaussianPosterior (π : Measure ℝ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := π.tilted fun θ ↦ -(x - θ) ^ 2 / (2 * v)
  measurable' := Measure.measurable_tilted π (by fun_prop)

/-- The defining formula of `gaussianPosterior`, as an exponential tilt of `π`. -/
lemma gaussianPosterior_apply (π : Measure ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPosterior π v x = π.tilted fun θ ↦ -(x - θ) ^ 2 / (2 * v) := (rfl)

/-- The posterior laws of the zero measure are zero. -/
@[simp]
lemma gaussianPosterior_zero_measure (v : ℝ≥0) (x : ℝ) : gaussianPosterior 0 v x = 0 := by
  rw [gaussianPosterior_apply, tilted_zero_measure]

/-- The posterior laws of a Dirac mass are this Dirac mass. -/
@[simp]
lemma gaussianPosterior_dirac (θ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPosterior (Measure.dirac θ) v x = Measure.dirac θ := by
  rw [gaussianPosterior_apply, TauCeti.tilted_dirac]

/-- Where the marginal density of `π` is infinite, the posterior law is zero. -/
lemma gaussianPosterior_eq_zero_of_lintegral_eq_top (hx : ∫⁻ θ, gaussianPDF θ v x ∂π = ∞) :
    gaussianPosterior π v x = 0 := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hx
  rw [gaussianPosterior_apply]
  exact tilted_of_not_integrable fun h ↦ (integrable_exp_neg_sub_sq_div_iff hv).1 h hx

/-- The posterior laws are zero or probability measures. -/
instance (x : ℝ) : IsZeroOrProbabilityMeasure (gaussianPosterior π v x) := by
  rw [gaussianPosterior_apply]
  infer_instance

/-- For a nonzero finite measure `π`, the posterior laws are probability measures. -/
instance [IsFiniteMeasure π] [NeZero π] : IsMarkovKernel (gaussianPosterior π v) where
  isProbabilityMeasure x := by
    rw [gaussianPosterior_apply]
    exact isProbabilityMeasure_tilted (integrable_exp_neg_sub_sq_div π v x)

/-- For `v ≠ 0` and a nonzero measure `π` with a finite marginal density at `x`, the posterior law
given `x` is a probability measure. -/
lemma isProbabilityMeasure_gaussianPosterior [NeZero π] (hv : v ≠ 0)
    (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) : IsProbabilityMeasure (gaussianPosterior π v x) := by
  rw [gaussianPosterior_apply]
  exact isProbabilityMeasure_tilted ((integrable_exp_neg_sub_sq_div_iff hv).2 hx)

/-- **Bayes' formula for a Gaussian observation**: for `v ≠ 0`, the posterior law given `x` has the
density `θ ↦ gaussianPDFReal θ v x / gaussianConvPDFReal π v x` with respect to `π`. -/
theorem gaussianPosterior_eq_withDensity (π : Measure ℝ) (hv : v ≠ 0) (x : ℝ) :
    gaussianPosterior π v x = π.withDensity fun θ ↦
      ENNReal.ofReal (gaussianPDFReal θ v x / gaussianConvPDFReal π v x) := by
  have hc : (√(2 * Real.pi * v))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPosterior_apply, Measure.tilted, gaussianConvPDFReal_def, gaussianPDFReal_def,
    integral_const_mul, mul_div_mul_left _ _ hc]

/-- **`gaussianPosterior` is a version of the posterior**: for a finite measure `π`, `v ≠ 0` and a
finite kernel `κ` with `κ θ = 𝒩(θ, v)` for `π`-almost every `θ`, it is equal to `κ†π` at almost
every observation. -/
theorem gaussianPosterior_ae_eq_posterior [IsFiniteMeasure π] [IsFiniteKernel κ] (hv : v ≠ 0)
    (hκ : ∀ᵐ θ ∂π, κ θ = gaussianReal θ v) : gaussianPosterior π v =ᵐ[κ ∘ₘ π] κ†π := by
  rcases eq_zero_or_neZero π with rfl | hπ
  · simp [Filter.EventuallyEq]
  filter_upwards [posterior_eq_withDensity_of_eq_withDensity (p := fun θ x ↦ gaussianPDF θ v x)
    (μ := volume) (by fun_prop) (hκ.mono fun θ hθ ↦ by rw [hθ, gaussianReal_of_var_ne_zero θ hv])]
    with x hx
  have hfin := lintegral_gaussianPDF_mean_ne_top π v x
  simp_rw [hx, gaussianPosterior_eq_withDensity π hv, gaussianPDF_def,
    ENNReal.ofReal_div_of_pos (gaussianConvPDFReal_pos hv hfin), ofReal_gaussianConvPDFReal hfin,
    gaussianPDF_def]

/-! ### The posterior laws as an exponential family -/

/-- For `v ≠ 0` and a measure `π` with a finite marginal density, the posterior laws have all their
exponential moments. -/
lemma integrableExpSet_id_gaussianPosterior (hv : v ≠ 0)
    (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ) :
    integrableExpSet id (gaussianPosterior π v x) = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  have h (y : ℝ) := (integrable_exp_neg_sub_sq_div_iff hv).2 (hπ y)
  rw [integrableExpSet, mem_ofPred_eq, gaussianPosterior_apply, integrable_tilted_iff (h x)]
  -- completing the square, the weight is a multiple of the likelihood of the observation `x + v t`
  refine ((h (x + v * t)).const_mul (Real.exp (x * t + v * t ^ 2 / 2))).congr
    (.of_forall fun θ ↦ ?_)
  simp only [smul_eq_mul, id, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- For `v ≠ 0` and a measure `π` with a finite marginal density, the posterior laws have all their
moments. -/
lemma memLp_id_gaussianPosterior (hv : v ≠ 0) (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ)
    (p : ℝ≥0) : MemLp id p (gaussianPosterior π v x) :=
  memLp_of_mem_interior_integrableExpSet
    (by simp [integrableExpSet_id_gaussianPosterior hv hπ]) p

/-- The exponents of the posterior laws at `x` and at `0` differ by `x / v * θ`, up to a term that
does not depend on `θ`. -/
private lemma neg_zero_sub_sq_div_add_eq (v : ℝ≥0) (x : ℝ) :
    ((fun θ : ℝ ↦ -(0 - θ) ^ 2 / (2 * v)) + fun θ ↦ x / v * id θ) =
      (fun θ ↦ -(x - θ) ^ 2 / (2 * v)) + fun _ ↦ x ^ 2 / (2 * v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · ext θ
    simp
  ext θ
  simp only [Pi.add_apply, id]
  field_simp
  ring

/-- **The posterior laws are an exponential family**, generated by the posterior law at `0`: for a
measure `π` with a finite marginal density at `0`, the posterior law at `x` is its tilt by
`θ ↦ x / v * θ`. -/
theorem gaussianPosterior_eq_tilted (h0 : ∫⁻ θ, gaussianPDF θ v 0 ∂π ≠ ∞) (x : ℝ) :
    gaussianPosterior π v x = (gaussianPosterior π v 0).tilted fun θ ↦ x / v * id θ := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h : gaussianPosterior π 0 x = gaussianPosterior π 0 0 := by simp [gaussianPosterior_apply]
    rcases eq_zero_or_isProbabilityMeasure (gaussianPosterior π 0 0) with h' | h' <;> simp [h, h']
  rw [gaussianPosterior_apply π v 0, tilted_tilted ((integrable_exp_neg_sub_sq_div_iff hv).2 h0),
    neg_zero_sub_sq_div_add_eq, gaussianPosterior_apply]
  -- a constant term in the exponent does not change the tilt
  simp only [Measure.tilted, Pi.add_apply, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_ne_zero _)]

/-- For a measure `π` with a finite marginal density at `0`, the function `gaussianConvPDFReal π v`
is at `x`, up to a Gaussian factor, the moment generating function at `x / v` of the posterior law
at `0`. For `v = 0` both sides are zero. -/
theorem gaussianConvPDFReal_eq_mul_mgf (h0 : ∫⁻ θ, gaussianPDF θ v 0 ∂π ≠ ∞) (x : ℝ) :
    gaussianConvPDFReal π v x = gaussianConvPDFReal π v 0 * Real.exp (-(x ^ 2 / (2 * v))) *
      mgf id (gaussianPosterior π v 0) (x / v) := by
  rcases eq_zero_or_neZero π with rfl | hπ
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos := integral_exp_pos ((integrable_exp_neg_sub_sq_div_iff hv).2 h0)
  simp only [mgf, gaussianPosterior_apply, integral_exp_tilted, neg_zero_sub_sq_div_add_eq]
  simp only [gaussianConvPDFReal_def, gaussianPDFReal_def, integral_const_mul, Pi.add_apply,
    Real.exp_add, integral_mul_const, Real.exp_neg]
  generalize ∫ θ, Real.exp (-(0 - θ) ^ 2 / (2 * v)) ∂π = I at hpos ⊢
  field_simp

/-- **A convolution with a Gaussian law has a smooth density**: for a measure `π` with a finite
marginal density, the function `gaussianConvPDFReal π v` is of class `C^n` for every `n`. For
`n = ω` it is analytic. For `v = 0` it is the zero function, and the statement is trivial. -/
@[fun_prop]
theorem contDiff_gaussianConvPDFReal (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞)
    {n : WithTop ℕ∞} : ContDiff ℝ n (gaussianConvPDFReal π v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [funext (gaussianConvPDFReal_zero_var π)] using contDiff_const
  rw [funext (gaussianConvPDFReal_eq_mul_mgf (hπ 0))]
  have h : ContDiff ℝ n (mgf id (gaussianPosterior π v 0)) := contDiff_iff_contDiffAt.2 fun t ↦
    (analyticAt_mgf (by simp [integrableExpSet_id_gaussianPosterior hv hπ])).contDiffAt
  fun_prop

/-- **The convolution of two Gaussian laws**: for `v ≠ 0` and the Gaussian law `π` of mean `m` and
variance `u`, `gaussianConvPDFReal π v` is, at every point, the density of the Gaussian law of mean
`m` and variance `u + v`. -/
@[simp]
theorem gaussianConvPDFReal_gaussianReal (m : ℝ) (u : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    gaussianConvPDFReal (gaussianReal m u) v x = gaussianPDFReal m (u + v) x := by
  have hfin := lintegral_gaussianPDF_mean_ne_top (gaussianReal m u) v
  have hc : Continuous (gaussianConvPDFReal (gaussianReal m u) v) :=
    (contDiff_gaussianConvPDFReal (n := 0) hfin).continuous
  have hc' : Continuous (gaussianPDFReal m (u + v)) := by
    unfold gaussianPDFReal
    fun_prop
  -- the two functions are densities of the same law, and they are continuous
  have h := conv_gaussianReal_eq_withDensity hv (ae_of_all _ hfin)
  rw [gaussianReal_conv_gaussianReal, add_zero, gaussianReal_of_var_ne_zero m (by positivity),
    withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at h
  refine congrFun ((hc.ae_eq_iff_eq volume hc').1 ?_) x
  filter_upwards [h] with y hy
  exact ((ENNReal.ofReal_eq_ofReal_iff (gaussianPDFReal_nonneg _ _ _)
    (gaussianConvPDFReal_nonneg _ _ _)).1 hy).symm

/-! ### Tweedie's formula -/

/-- For a nonzero measure `π` with a finite marginal density at `0` and at `x`, the logarithm of
`gaussianConvPDFReal π v` is at `x`, up to a quadratic polynomial, the cumulant generating function
at `x / v` of the posterior law at `0`. For `v = 0` both sides are zero. -/
theorem log_gaussianConvPDFReal [NeZero π] (h0 : ∫⁻ θ, gaussianPDF θ v 0 ∂π ≠ ∞)
    (hx : ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) :
    Real.log (gaussianConvPDFReal π v x) = Real.log (gaussianConvPDFReal π v 0) -
      x ^ 2 / (2 * v) + cgf id (gaussianPosterior π v 0) (x / v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos0 := gaussianConvPDFReal_pos hv h0
  have hmgf : mgf id (gaussianPosterior π v 0) (x / v) ≠ 0 := fun h ↦
    (gaussianConvPDFReal_pos hv hx).ne' (by rw [gaussianConvPDFReal_eq_mul_mgf h0, h, mul_zero])
  rw [gaussianConvPDFReal_eq_mul_mgf h0, Real.log_mul (by positivity) hmgf,
    Real.log_mul hpos0.ne' (by positivity), Real.log_exp, ← sub_eq_add_neg, cgf]

/-- For a nonzero measure `π` with a finite marginal density, the derivative at `x` of the logarithm
of `gaussianConvPDFReal π v` is the difference between the posterior mean and `x`, divided by `v`.
For `v = 0` the function and this quotient are zero, and the statement is trivial. -/
theorem hasDerivAt_log_gaussianConvPDFReal [NeZero π] (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞)
    (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (gaussianConvPDFReal π v y))
      ((∫ θ, θ ∂gaussianPosterior π v x - x) / v) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hasDerivAt_const x (0 : ℝ)
  have ht : x / v ∈ interior (integrableExpSet id (gaussianPosterior π v 0)) := by
    simp [integrableExpSet_id_gaussianPosterior hv hπ]
  have h1 : HasDerivAt (fun y ↦ cgf id (gaussianPosterior π v 0) (y / v))
      (deriv (cgf id (gaussianPosterior π v 0)) (x / v) * (1 / v)) x :=
    HasDerivAt.comp (h₂ := cgf id (gaussianPosterior π v 0)) x
      (analyticAt_cgf ht).differentiableAt.hasDerivAt ((hasDerivAt_id' x).div_const _)
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * v)) (x / v) x := by
    refine ((hasDerivAt_pow 2 x).div_const (2 * (v : ℝ))).congr_deriv ?_
    push_cast
    field_simp
  rw [funext fun y ↦ log_gaussianConvPDFReal (hπ 0) (hπ y)]
  refine ((h2.const_sub _).add h1).congr_deriv ?_
  rw [← integral_tilted_mul_self ht, ← gaussianPosterior_eq_tilted (hπ 0) x]
  simp only [id]
  ring

/-- For a measure `π` with a finite marginal density, the derivative at `x` of the posterior mean is
the posterior variance, divided by `v`. For `v = 0` the law `gaussianPosterior π v y` does not
depend on `y`, the quotient is zero, and the statement is trivial. -/
theorem hasDerivAt_integral_id_gaussianPosterior (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞)
    (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ θ, θ ∂gaussianPosterior π v y)
      (Var[id; gaussianPosterior π v x] / v) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [gaussianPosterior_apply] using hasDerivAt_const x _
  have ht (y : ℝ) : y / v ∈ interior (integrableExpSet id (gaussianPosterior π v 0)) := by
    simp [integrableExpSet_id_gaussianPosterior hv hπ]
  have h (y : ℝ) : ∫ θ, θ ∂gaussianPosterior π v y =
      deriv (cgf id (gaussianPosterior π v 0)) (y / v) := by
    rw [gaussianPosterior_eq_tilted (hπ 0) y]
    exact integral_tilted_mul_self (ht y)
  have hvar : Var[id; gaussianPosterior π v x] =
      deriv (deriv (cgf id (gaussianPosterior π v 0))) (x / v) := by
    rw [gaussianPosterior_eq_tilted (hπ 0) x, variance_tilted_mul (ht x), iteratedDeriv_succ,
      iteratedDeriv_one]
  rw [funext h, hvar, div_eq_mul_one_div]
  exact (analyticAt_cgf (ht x)).deriv.differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const _)

/-- **Tweedie's formula for the posterior mean**: for `v ≠ 0` and a nonzero measure `π` with a
finite marginal density `f`, the posterior mean given `x` is `x + v (log f)'(x)`. -/
theorem integral_id_gaussianPosterior [NeZero π] (hv : v ≠ 0)
    (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ) :
    ∫ θ, θ ∂gaussianPosterior π v x =
      x + v * deriv (fun y ↦ Real.log (gaussianConvPDFReal π v y)) x := by
  rw [(hasDerivAt_log_gaussianConvPDFReal hπ x).deriv]
  field_simp
  ring

/-- **Tweedie's formula for the posterior variance**: for `v ≠ 0` and a nonzero measure `π` with a
finite marginal density `f`, the posterior variance given `x` is `v + v ^ 2 (log f)''(x)`. -/
theorem variance_id_gaussianPosterior [NeZero π] (hv : v ≠ 0)
    (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ) :
    Var[id; gaussianPosterior π v x] =
      v + v ^ 2 * iteratedDeriv 2 (fun y ↦ Real.log (gaussianConvPDFReal π v y)) x := by
  have h := ((hasDerivAt_integral_id_gaussianPosterior hπ x).fun_sub
    (hasDerivAt_id' x)).div_const (v : ℝ)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun y ↦ (hasDerivAt_log_gaussianConvPDFReal hπ y).deriv, h.deriv]
  field_simp
  ring

/-! ### Log-concavity -/

/-- **The marginal density is log-concave if and only if the posterior variance is at most `v`**:
for `v ≠ 0` and a measure `π` with a finite marginal density, this density is log-concave if and
only if, at every `x`, the variance of the posterior law given `x` is at most the variance `v` of
the observation. -/
theorem logConcave_lintegral_gaussianPDF_mean_iff_variance_le (hv : v ≠ 0)
    (hπ : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) :
    TauCeti.LogConcave (fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π) ↔
      ∀ x, Var[id; gaussianPosterior π v x] ≤ v := by
  rcases eq_zero_or_neZero π with rfl | hπ0
  · simpa using TauCeti.logConcave_const 0
  have hd : ContDiff ℝ 2 fun x ↦ Real.log (gaussianConvPDFReal π v x) :=
    (contDiff_gaussianConvPDFReal hπ).log fun x ↦ (gaussianConvPDFReal_pos hv (hπ x)).ne'
  have hexp (x : ℝ) : ∫⁻ θ, gaussianPDF θ v x ∂π =
      ENNReal.ofReal (Real.exp (Real.log (gaussianConvPDFReal π v x))) := by
    rw [Real.exp_log (gaussianConvPDFReal_pos hv (hπ x)), ofReal_gaussianConvPDFReal (hπ x)]
  rw [funext hexp, TauCeti.logConcave_ofReal_exp_iff,
    convex_univ.concaveOn_iff_deriv2_nonpos isOpen_univ
      (hd.differentiable two_ne_zero).differentiableOn hd.differentiable_deriv_two.differentiableOn]
  have hv' : (0 : ℝ) < v ^ 2 := by positivity
  simp [variance_id_gaussianPosterior hv hπ, iteratedDeriv_eq_iterate,
    mul_nonpos_iff_pos_imp_nonpos, hv']

/-- **The marginal density of a log-concave measure is log-concave**: if the measure `π`, possibly
of infinite mass, has the Prékopa–Leindler property at every weight `0 ≤ t ≤ 1`, for instance if it
has a log-concave density or is a Dirac mass, then its marginal density is log-concave. For `v = 0`
it is the zero function, and the statement is trivial. -/
theorem logConcave_lintegral_gaussianPDF_mean
    (hπ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → π.HasPrekopaLeindler t) (v : ℝ≥0) :
    TauCeti.LogConcave fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π :=
  -- the linear map exchanges the observation and the mean: its value at `(x, θ)` is `(θ, x)`
  ((logConcave_uncurry_gaussianPDF v).comp_affineMap
    (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap).lintegral_prod_right hπ
    (Measurable.comp (g := fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2) (by fun_prop) measurable_swap)

/-- **The posterior variance for a log-concave prior**: if the measure `π`, possibly of infinite
mass, has the Prékopa–Leindler property at every weight `0 ≤ t ≤ 1`, for instance if it has a
log-concave density, if its marginal density is finite, and if `v ≠ 0`, then the posterior variance
is at most the variance `v` of the observation, at every `x`. -/
theorem variance_id_gaussianPosterior_le_of_hasPrekopaLeindler
    (hπ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → π.HasPrekopaLeindler t) (hv : v ≠ 0)
    (hfin : ∀ x, ∫⁻ θ, gaussianPDF θ v x ∂π ≠ ∞) (x : ℝ) :
    Var[id; gaussianPosterior π v x] ≤ v :=
  (logConcave_lintegral_gaussianPDF_mean_iff_variance_le hv hfin).1
    (logConcave_lintegral_gaussianPDF_mean hπ v) x

/-- The posterior laws of a measure `π` carried by the interval `[a, b]` have a variance at most
`((b - a) / 2) ^ 2`. -/
theorem variance_id_gaussianPosterior_le_sq_of_ae_mem_Icc {a b : ℝ} (hπ : ∀ᵐ θ ∂π, θ ∈ Icc a b)
    (v : ℝ≥0) (x : ℝ) : Var[id; gaussianPosterior π v x] ≤ ((b - a) / 2) ^ 2 := by
  rcases eq_zero_or_isProbabilityMeasure (gaussianPosterior π v x) with h | h
  · rw [h, variance_zero_measure]
    positivity
  · refine variance_le_sq_of_bounded ?_ aemeasurable_id
    rw [gaussianPosterior_apply]
    exact (tilted_absolutelyContinuous _ _).ae_le hπ

/-- **The marginal density of a measure carried by a short interval is log-concave**: if the finite
measure `π` is carried by an interval `[a, b]` of length at most twice the standard deviation `√v`
of the observation, then its marginal density is log-concave. -/
theorem logConcave_lintegral_gaussianPDF_mean_of_ae_mem_Icc [IsFiniteMeasure π] {a b : ℝ}
    (hπ : ∀ᵐ θ ∂π, θ ∈ Icc a b) (hab : b - a ≤ 2 * √v) :
    TauCeti.LogConcave fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using TauCeti.logConcave_const 0
  rcases eq_zero_or_neZero π with rfl | hπ0
  · simpa using TauCeti.logConcave_const 0
  obtain ⟨θ, hθ⟩ := hπ.exists
  refine (logConcave_lintegral_gaussianPDF_mean_iff_variance_le hv
    (lintegral_gaussianPDF_mean_ne_top π v)).2 fun x ↦ ?_
  calc Var[id; gaussianPosterior π v x]
  _ ≤ ((b - a) / 2) ^ 2 := variance_id_gaussianPosterior_le_sq_of_ae_mem_Icc hπ v x
  _ ≤ √v ^ 2 := by
    gcongr
    · linarith [hθ.1, hθ.2]
    · linarith
  _ = v := Real.sq_sqrt v.coe_nonneg

/-- **The marginal density of a convolution with a log-concave measure is log-concave**: if the
measure `π`, possibly of infinite mass, has the Prékopa–Leindler property at every weight
`0 ≤ t ≤ 1`, for instance if it has a log-concave density, and if the marginal density of the
s-finite measure `π'` is log-concave, then the marginal density of `π ∗ π'` is log-concave. -/
theorem logConcave_lintegral_gaussianPDF_mean_conv [SFinite π']
    (hπ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → π.HasPrekopaLeindler t)
    (hπ' : TauCeti.LogConcave fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π') :
    TauCeti.LogConcave fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂(π ∗ π') := by
  have hm : Measurable fun x ↦ ∫⁻ θ, gaussianPDF θ v x ∂π' :=
    Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2) (by fun_prop)
  simp_rw [lintegral_gaussianPDF_mean_conv]
  -- the value of the linear map at `(x, θ)` is `x - θ`, by definition
  exact (hπ'.comp_affineMap
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap).lintegral_prod_right hπ
    (hm.comp (measurable_fst.sub measurable_snd))

end ProbabilityTheory
