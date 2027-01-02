/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import LMLExplore.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# One-sided Gaussian mixtures of exponentials

The mixture of the exponentials `exp (g s - g² t / 2)` over a standard Gaussian variable `g` is
`exp (s² / (2 (1 + t))) / √(1 + t)`, which is large if `|s|` is large compared with `√t`. To detect
only large positive values of `s`, the *one-sided Gaussian mixture* replaces `g` by its positive
part `g⁺`: it is `∫ exp (g⁺ s - (g⁺)² t / 2) d𝒩(0, 1)(g)`. In the applications, `s` is a sum of
centered observations and `t` is its variance proxy. The one-sided mixture is monotone in `s`, so a
bound on its expectation for a sum centered at the mean of the observations also holds for a sum
centered at a larger value.

The one-sided mixture has a closed form with the distribution function `Φ` of the standard Gaussian
law, `1 / 2 + exp (s² / (2 (1 + t))) / √(1 + t) * Φ(s / √(1 + t))`. For `0 ≤ s`, it is at least half
of the mixture over `g`.

## Main definitions

* `LMLExplore.oneSidedGaussianMixture s t`: the one-sided Gaussian mixture, with values in `ℝ≥0∞`.

## Main statements

* `LMLExplore.oneSidedGaussianMixture_mono`: the mixture is monotone in `s`.
* `LMLExplore.oneSidedGaussianMixture_eq`: the closed form, for `-1 < t`.
* `LMLExplore.continuous_oneSidedGaussianMixture`: the mixture is continuous in `s`, for `-1 < t`.
* `LMLExplore.ofReal_exp_div_le_oneSidedGaussianMixture`: for `0 ≤ t`, the mixture is at least
  `exp ((s⁺)² / (2 (1 + t))) / (2 √(1 + t))`.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/SecondOrderIdentification/Basic.lean` and
the lower bound from `EValuesResearch/Results/SecondOrderIdentification/ExplicitEvidence.lean`, in
`RemyDegenne/evalues_research` at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 6.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

open scoped ENNReal NNReal

namespace LMLExplore

variable {s t : ℝ}

/-- The **one-sided Gaussian mixture** of the exponentials `exp (g s - g ^ 2 t / 2)`
[EVR26, Note 67, Section 6]: the integral of `exp (g⁺ s - (g⁺) ^ 2 t / 2)` over a standard Gaussian
variable `g`, with positive part `g⁺`. -/
noncomputable def oneSidedGaussianMixture (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (exp (max g 0 * s - max g 0 ^ 2 * t / 2)) ∂gaussianReal 0 1

/-- The defining formula of `oneSidedGaussianMixture`. -/
lemma oneSidedGaussianMixture_def (s t : ℝ) : oneSidedGaussianMixture s t =
    ∫⁻ g, ENNReal.ofReal (exp (max g 0 * s - max g 0 ^ 2 * t / 2)) ∂gaussianReal 0 1 := (rfl)

/-- The one-sided Gaussian mixture `oneSidedGaussianMixture s t` is monotone in `s`. -/
@[gcongr]
lemma oneSidedGaussianMixture_mono {s' : ℝ} (hs : s ≤ s') (t : ℝ) :
    oneSidedGaussianMixture s t ≤ oneSidedGaussianMixture s' t := by
  simp only [oneSidedGaussianMixture_def]
  gcongr

/-- The one-sided Gaussian mixture is measurable in its two arguments. -/
@[fun_prop]
lemma measurable_oneSidedGaussianMixture :
    Measurable fun p : ℝ × ℝ ↦ oneSidedGaussianMixture p.1 p.2 := by
  simp only [oneSidedGaussianMixture_def]
  exact Measurable.lintegral_prod_right'
    (f := fun p : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (exp (max p.2 0 * p.1.1 - max p.2 0 ^ 2 * p.1.2 / 2))) (by fun_prop)

/-- **The one-sided Gaussian mixture in closed form**: for `-1 < t`, it is
`1 / 2 + exp (s ^ 2 / (2 (1 + t))) / √(1 + t) * Φ(s / √(1 + t))`, where `Φ` is the cumulative
distribution function of the standard Gaussian law. -/
theorem oneSidedGaussianMixture_eq (ht : -1 < t) (s : ℝ) :
    oneSidedGaussianMixture s t = ENNReal.ofReal (1 / 2 + (√(1 + t))⁻¹ *
      exp (s ^ 2 / (2 * (1 + t))) * cdf (gaussianReal 0 1) (s / √(1 + t))) := by
  have h : 0 < 1 + t := by linarith
  have hv : (1 + t)⁻¹.toNNReal ≠ 0 := by simpa using h
  set f : ℝ → ℝ≥0∞ := fun g ↦ ENNReal.ofReal (exp (max g 0 * s - max g 0 ^ 2 * t / 2)) with hf
  set c : ℝ := (√(1 + t))⁻¹ * exp (s ^ 2 / (2 * (1 + t)))
  have hc : 0 ≤ c := by positivity
  -- on `g ≤ 0`, the integrand is `1`
  have h_neg : ∫⁻ g in Set.Iic 0, f g ∂gaussianReal 0 1 = ENNReal.ofReal (1 / 2) := by
    calc ∫⁻ g in Set.Iic 0, f g ∂gaussianReal 0 1
    _ = gaussianReal 0 1 (Set.Iic 0) := by
      rw [← setLIntegral_one]
      exact setLIntegral_congr_fun measurableSet_Iic fun g hg ↦ by
        simp [hf, max_eq_right (Set.mem_Iic.1 hg)]
    _ = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_measureReal, ← cdf_eq_real, cdf_gaussianReal_self 0 one_ne_zero]
  -- on `0 < g`, it is the density of a multiple of a Gaussian law
  have h_pos : ∫⁻ g in Set.Ioi 0, f g ∂gaussianReal 0 1 =
      ENNReal.ofReal (c * cdf (gaussianReal 0 1) (s / √(1 + t))) := by
    have h_arg : (s / (1 + t) - 0) / √((1 + t)⁻¹.toNNReal : ℝ) = s / √(1 + t) := by
      rw [Real.coe_toNNReal _ (by positivity), sqrt_inv]
      field_simp
      simp [sq_sqrt h.le]
    calc ∫⁻ g in Set.Ioi 0, f g ∂gaussianReal 0 1
    _ = (gaussianReal 0 1).withDensity
          (fun g ↦ ENNReal.ofReal (exp (g * s - g ^ 2 * t / 2))) (Set.Ioi 0) := by
      rw [withDensity_apply _ measurableSet_Ioi]
      exact setLIntegral_congr_fun measurableSet_Ioi fun g hg ↦ by
        simp only [hf, max_eq_left (Set.mem_Ioi.1 hg).le]
    _ = ENNReal.ofReal c * gaussianReal (s / (1 + t)) (1 + t)⁻¹.toNNReal (Set.Ioi 0) := by
      rw [withDensity_ofReal_exp_mul_sub_sq_mul_gaussianReal ht, smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal (c * cdf (gaussianReal 0 1) (s / √(1 + t))) := by
      rw [ENNReal.ofReal_mul hc, ← h_arg, ← measureReal_Ioi_gaussianReal_eq_cdf _ hv,
        ofReal_measureReal]
  rw [oneSidedGaussianMixture_def, ← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))),
    Set.compl_Iic, h_neg, h_pos, ← ENNReal.ofReal_add (by positivity)]
  have := cdf_nonneg (gaussianReal 0 1) (s / √(1 + t))
  positivity

/-- The one-sided Gaussian mixture is finite for `-1 < t`. -/
lemma oneSidedGaussianMixture_ne_top (ht : -1 < t) (s : ℝ) : oneSidedGaussianMixture s t ≠ ∞ := by
  rw [oneSidedGaussianMixture_eq ht]
  exact ENNReal.ofReal_ne_top

/-- For `-1 < t`, the one-sided Gaussian mixture is continuous in `s`. -/
lemma continuous_oneSidedGaussianMixture (ht : -1 < t) :
    Continuous fun s ↦ oneSidedGaussianMixture s t := by
  simp only [oneSidedGaussianMixture_eq ht]
  have := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- A lower bound on the one-sided Gaussian mixture, for `0 ≤ t`: it is at least
`exp ((s⁺) ^ 2 / (2 (1 + t))) / (2 √(1 + t))`, where `s⁺` is the positive part of `s`. -/
lemma ofReal_exp_div_le_oneSidedGaussianMixture (ht : 0 ≤ t) (s : ℝ) :
    ENNReal.ofReal (exp (max s 0 ^ 2 / (2 * (1 + t))) / (2 * √(1 + t))) ≤
      oneSidedGaussianMixture s t := by
  -- by monotonicity of the distribution function, and since the mixture is at least `1 / 2`
  rw [oneSidedGaussianMixture_eq (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total s 0 with hs | hs
  · have h1 : 1 ≤ √(1 + t) := one_le_sqrt.2 (by linarith)
    have h2 := cdf_nonneg (gaussianReal 0 1) (s / √(1 + t))
    have h3 : 1 / (2 * √(1 + t)) ≤ 1 / 2 := by gcongr; linarith
    rw [max_eq_right hs, zero_pow two_ne_zero, zero_div, exp_zero]
    exact h3.trans (le_add_of_nonneg_right (by positivity))
  · have h : 1 / 2 ≤ cdf (gaussianReal 0 1) (s / √(1 + t)) := by
      rw [← cdf_gaussianReal_self 0 one_ne_zero]
      exact monotone_cdf _ (by positivity)
    rw [max_eq_left hs]
    calc exp (s ^ 2 / (2 * (1 + t))) / (2 * √(1 + t))
    _ = (√(1 + t))⁻¹ * exp (s ^ 2 / (2 * (1 + t))) * (1 / 2) := by field_simp
    _ ≤ (√(1 + t))⁻¹ * exp (s ^ 2 / (2 * (1 + t))) * cdf (gaussianReal 0 1) (s / √(1 + t)) := by
      gcongr
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end LMLExplore
