/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Gaussian.Real

import LMLExplore.Probability.Martingale.LikelihoodRatio.Mixture.Gaussian

/-!
# The extended Ville sets of a Gaussian mean depend on the sample by its mean

For Gaussian observations of variance `v ≠ 0` and unknown mean, a prior `π`, and a sample `y` of
size `n ≥ 1` with mean `c = 𝔼 i, y i`, the mixture likelihood ratio of `y` against `θ₀` is the one
of a single observation `c` of variance `v / n`
(`ProbabilityTheory.mixtureLikelihoodRatio_gaussianPDF_eq_div`). The function of `θ₀` that is
compared with the level in the extended Ville set of `y` is then an integral of the minimum of two
functions of one observation, which depends on `y` only through `c` and `n`.

## Main statements

* `ProbabilityTheory.extendedVilleCalibration_gaussianPDF_eq_lintegral_min`: for every measure `π`
  on `ℝ`, a variance `v ≠ 0` and a nonempty finite sample `y`, the formula for the calibration at
  the mixture likelihood ratio of `y`.

## Implementation notes

This file is adapted from `EValuesResearch/Results/ExtendedVille/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {v : ℝ≥0}

/-- **The calibration of the extended Ville sets depends on a Gaussian sample by its mean.** For a
variance `v ≠ 0`, every measure `π` on `ℝ` and a nonempty finite sample `y` of size `n` with mean
`c`, the calibration at the mixture likelihood ratio of `y` against `θ₀` is the integral over `z` of
the minimum of the density of `𝒩(θ₀, v)` at `z` and of `a * ∫⁻ θ, gaussianPDF θ v z ∂π`, where `a`
is the density of `𝒩(θ₀, v / n)` at `c` divided by the marginal density at `c` of an observation of
variance `v / n`. -/
theorem extendedVilleCalibration_gaussianPDF_eq_lintegral_min (hv : v ≠ 0) (π : Measure ℝ)
    (y : ι → ℝ) (θ₀ : ℝ) :
    extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π θ₀
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π y θ₀) =
      ∫⁻ z, min (gaussianPDF θ₀ v z)
        (gaussianPDF θ₀ (v / Fintype.card ι) (𝔼 i, y i) /
          (∫⁻ θ, gaussianPDF θ (v / Fintype.card ι) (𝔼 i, y i) ∂π) *
            ∫⁻ θ, gaussianPDF θ v z ∂π) := by
  rw [extendedVilleCalibration_eq_lintegral_min (f := fun θ ↦ gaussianPDF θ v) (by fun_prop)
    (ae_of_all _ fun _ ↦ gaussianPDF_ne_top), mixtureLikelihoodRatio_gaussianPDF_eq_div hv,
    ENNReal.inv_div (.inl gaussianPDF_ne_top) (.inl (gaussianPDF_pos _ (by positivity) _).ne')]

end ProbabilityTheory
