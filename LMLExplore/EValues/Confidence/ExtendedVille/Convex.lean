/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

import LMLExplore.Analysis.Convex.LogConcave

/-!
# Convexity of the extended Ville sets

Let `f θ` be densities with respect to a measure `ρ`, and let `π` be a prior, possibly of infinite
mass. If the density `f θ z` is log-concave jointly in the parameter and the observation, and if the
marginal density `z ↦ ∫⁻ θ, f θ z ∂π` of one observation is log-concave, then the extended Ville
sets are convex, for every level and every sample of every size, the empty one included [CKC25]. The
prior is not assumed to be log-concave.

The parameters and the observations lie in real vector spaces, and `ρ` has the Prékopa–Leindler
property at every weight, as additive Haar measures do
(`MeasureTheory.Measure.hasPrekopaLeindler_of_isAddHaarMeasure`).

## Main statements

The densities are finite, and jointly measurable and log-concave in the parameter and the
observation. The prior is s-finite and the marginal density is log-concave.

* `ProbabilityTheory.logConcave_extendedVilleCalibration_mixtureLikelihoodRatio`: for a sample `y`,
  the calibration at the mixture likelihood ratio of `y` against `θ₀` is a log-concave function of
  `θ₀`.
* `ProbabilityTheory.convex_extendedVilleSet`: the extended Ville sets are convex.

## Implementation notes

The proof is that of `EValuesResearch/Results/ExtendedVille/PosteriorVariance.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, for Gaussian observations. There the sample is
first replaced by its mean, which is not needed: the likelihood `θ₀ ↦ ∏ i, f θ₀ (y i)` of a sample
is a log-concave function of the parameter.

## References

* [CKC25] S. Cortinovis, V. Kilian and F. Caron, *Confidence sequences with informative,
  bounded-influence priors*, arXiv:2506.22925v3.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ 𝓨 ι : Type*} [MeasurableSpace Θ] [AddCommGroup Θ] [Module ℝ Θ] [Fintype ι]
  {f : Θ → 𝓨 → ℝ≥0∞} {π : Measure Θ}

/-- If the densities at the points of a sample `y` are finite and log-concave functions of the
parameter, then the inverse of the mixture likelihood ratio of `y` against `θ₀` is a log-concave
function of `θ₀`. -/
theorem logConcave_inv_mixtureLikelihoodRatio (π : Measure Θ) {y : ι → 𝓨}
    (hf_top : ∀ θ i, f θ (y i) ≠ ∞) (hf : ∀ i, TauCeti.LogConcave fun θ ↦ f θ (y i)) :
    TauCeti.LogConcave fun θ₀ ↦ (mixtureLikelihoodRatio f π y θ₀)⁻¹ := by
  by_cases h0 : ∫⁻ θ, ∏ i, f θ (y i) ∂π = 0
  · simpa [mixtureLikelihoodRatio_def, h0] using TauCeti.logConcave_const ∞
  have h (θ₀ : Θ) : (mixtureLikelihoodRatio f π y θ₀)⁻¹ =
      (∏ i, f θ₀ (y i)) * (∫⁻ θ, ∏ i, f θ (y i) ∂π)⁻¹ := by
    rw [mixtureLikelihoodRatio_def,
      ENNReal.inv_div (.inl (ENNReal.prod_ne_top fun i _ ↦ hf_top θ₀ i)) (.inr h0),
      div_eq_mul_inv]
  simp_rw [h]
  exact (TauCeti.LogConcave.finsetProd fun i _ ↦ hf i).mul (TauCeti.logConcave_const _)

variable [MeasurableSpace 𝓨] [AddCommGroup 𝓨] [Module ℝ 𝓨] {ρ : Measure 𝓨}

/-- **The calibration is log-concave in the parameter.** Let `ρ` have the Prékopa–Leindler property
at every weight, let the densities `f θ` be finite, and jointly measurable and log-concave in the
parameter and the observation, let the prior `π` be s-finite, and let the marginal density
`z ↦ ∫⁻ θ, f θ z ∂π` be log-concave. Then, for every finite sample `y`, the calibration of the
extended Ville sets at the mixture likelihood ratio of `y` against `θ₀` is a log-concave function of
`θ₀`. -/
theorem logConcave_extendedVilleCalibration_mixtureLikelihoodRatio [SFinite π]
    (hρ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → ρ.HasPrekopaLeindler t) (hf : Measurable (uncurry f))
    (hf_top : ∀ θ z, f θ z ≠ ∞) (hfc : TauCeti.LogConcave (uncurry f))
    (hπ : TauCeti.LogConcave fun z ↦ ∫⁻ θ, f θ z ∂π) (y : ι → 𝓨) :
    TauCeti.LogConcave fun θ₀ ↦
      extendedVilleCalibration ρ f π θ₀ (mixtureLikelihoodRatio f π y θ₀) := by
  simp_rw [fun θ₀ c ↦ extendedVilleCalibration_eq_lintegral_min (hf.of_uncurry_left (x := θ₀))
    (hf_top θ₀) ρ π c]
  have hL : Measurable fun θ₀ ↦ mixtureLikelihoodRatio f π y θ₀ := by
    simp_rw [mixtureLikelihoodRatio_def]
    exact measurable_const.div (Finset.measurable_fun_prod _ fun i _ ↦ hf.of_uncurry_right)
  refine TauCeti.LogConcave.lintegral_prod_right hρ (f := fun p : Θ × 𝓨 ↦
    min (f p.1 p.2) ((mixtureLikelihoodRatio f π y p.1)⁻¹ * ∫⁻ θ, f θ p.2 ∂π)) ?_ ?_
  · exact hf.min ((hL.inv.comp measurable_fst).mul (hf.lintegral_prod_left'.comp measurable_snd))
  · have hLc := logConcave_inv_mixtureLikelihoodRatio π (fun θ i ↦ hf_top θ (y i))
      fun i ↦ hfc.comp_prodMk_right (y i)
    exact TauCeti.LogConcave.min hfc ((hLc.comp_linearMap (LinearMap.fst ℝ Θ 𝓨)).mul
      (hπ.comp_linearMap (LinearMap.snd ℝ Θ 𝓨)))

/-- **A log-concave marginal density gives convex extended Ville sets** [CKC25]. Let `ρ` have the
Prékopa–Leindler property at every weight, let the densities `f θ` be finite, and jointly measurable
and log-concave in the parameter and the observation, let the prior `π` be s-finite, possibly of
infinite mass, and let the marginal density `z ↦ ∫⁻ θ, f θ z ∂π` of one observation be log-concave.
Then the extended Ville set of every finite sample is convex, at every level. -/
theorem convex_extendedVilleSet [SFinite π]
    (hρ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → ρ.HasPrekopaLeindler t) (hf : Measurable (uncurry f))
    (hf_top : ∀ θ z, f θ z ≠ ∞) (hfc : TauCeti.LogConcave (uncurry f))
    (hπ : TauCeti.LogConcave fun z ↦ ∫⁻ θ, f θ z ∂π) (α : ℝ≥0∞) (y : ι → 𝓨) :
    Convex ℝ (extendedVilleSet ρ f π α y) := by
  simpa only [← mem_extendedVilleSet_iff, ofPred_mem_eq] using
    (logConcave_extendedVilleCalibration_mixtureLikelihoodRatio hρ hf hf_top hfc hπ y).convex_ge α

end ProbabilityTheory
