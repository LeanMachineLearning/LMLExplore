/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.LikelihoodRatio.Mixture.Density
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Gaussian.Real

import LMLExplore.Probability.Distributions.Gaussian.Real

/-!
# The mixture likelihood ratio of a Gaussian mean

For Gaussian observations of variance `v ≠ 0` and unknown mean, a prior `π`, and a sample `y` of
size `n ≥ 1` with mean `c = 𝔼 i, y i`, let `m_w x = ∫⁻ θ, gaussianPDF θ w x ∂π` be the marginal
density of an observation of variance `w`. The mixture likelihood ratio of `y` against `θ₀` is
`m_{v / n} c / gaussianPDF θ₀ (v / n) c`: it is the one of a single observation `c` of variance
`v / n`.

## Main statements

* `ProbabilityTheory.mixtureLikelihoodRatio_gaussianPDF_eq_div`: the formula for the mixture
  likelihood ratio, for every measure `π` on `ℝ`, a variance `v ≠ 0` and a nonempty finite sample.

## Implementation notes

This file is adapted from `EValuesResearch/Results/ExtendedVille/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [Nonempty ι] {v : ℝ≥0}

/-- **The mixture likelihood ratio depends on a Gaussian sample by its mean.** For a variance
`v ≠ 0`, every measure `π` on `ℝ` and a nonempty finite sample `y` of size `n`, the mixture
likelihood ratio of `y` against `θ₀` is the marginal density of an observation of variance `v / n`
at the mean of `y`, divided by its density under `θ₀`. -/
theorem mixtureLikelihoodRatio_gaussianPDF_eq_div (hv : v ≠ 0) (π : Measure ℝ) (y : ι → ℝ)
    (θ₀ : ℝ) :
    mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π y θ₀ =
      (∫⁻ θ, gaussianPDF θ (v / Fintype.card ι) (𝔼 i, y i) ∂π) /
        gaussianPDF θ₀ (v / Fintype.card ι) (𝔼 i, y i) := by
  have hvn : v / Fintype.card ι ≠ 0 := by positivity
  have h (θ : ℝ) : (∏ i, gaussianPDF θ v (y i)) * gaussianPDF θ₀ (v / Fintype.card ι) (𝔼 i, y i) =
      (∏ i, gaussianPDF θ₀ v (y i)) * gaussianPDF θ (v / Fintype.card ι) (𝔼 i, y i) := by
    have h1 (θ : ℝ) : 0 ≤ ∏ i, gaussianPDFReal θ v (y i) :=
      Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _
    simp only [gaussianPDF_def, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      gaussianPDFReal_nonneg _ _ _, ← ENNReal.ofReal_mul (h1 _)]
    rw [LMLExplore.prod_gaussianPDFReal_mul_gaussianPDFReal_expect]
  rw [mixtureLikelihoodRatio_def, ENNReal.div_eq_div_iff (gaussianPDF_pos θ₀ hvn _).ne'
    gaussianPDF_ne_top (Finset.prod_ne_zero_iff.2 fun i _ ↦ (gaussianPDF_pos θ₀ hv _).ne')
    (ENNReal.prod_ne_top fun i _ ↦ gaussianPDF_ne_top)]
  rw [mul_comm (gaussianPDF θ₀ _ _), ← lintegral_mul_const _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_congr h

end ProbabilityTheory
