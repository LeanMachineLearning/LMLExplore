/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import LMLExplore.Probability.Distributions.Gaussian.Convolution

import LMLExplore.EValues.Confidence.ExtendedVille.Gaussian

/-!
# Posterior variance and the extended Ville sets of a Gaussian mean

For Gaussian observations of variance `v` and unknown mean, and a prior on the mean, possibly of
infinite mass, the extended Ville sets are intervals if the marginal density of one observation is
log-concave [CKC25] (`ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF`). If `v ≠ 0` and
the marginal density is finite, this condition is equivalent to a posterior variance of the mean
given one observation that is at most `v`, for every value of the observation
(`ProbabilityTheory.logConcave_lintegral_gaussianPDF_mean_iff_variance_le`). It holds for the priors
that are the convolution of a log-concave measure, possibly of infinite mass, and of a finite
measure carried by an interval of length at most `2 √v`, which need not be log-concave
[EVR26, Note 65, Theorem 5.3].

## Main statements

* `ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF_of_variance_le`: for a prior whose
  marginal density is finite almost everywhere, if the posterior variance given one observation is
  at most `v` for every value of it, then the extended Ville sets are intervals, for every level and
  every finite sample.
* `ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF_conv`: the extended Ville sets are
  intervals for a prior `π ∗ π'`, where `π` is s-finite and has the Prékopa–Leindler property at
  every weight, as the measures with a log-concave density do, and `π'` is a finite measure carried
  by an interval of length at most `2 √v`.

## Implementation notes

The posterior law given `x` is `ProbabilityTheory.gaussianPosterior π v x`, which is defined at
every `x` and for priors of infinite mass. For a finite prior it is equal to Mathlib's posterior at
almost every observation (`ProbabilityTheory.gaussianPosterior_ae_eq_posterior`).

The statements are adapted from `EValuesResearch/Results/ExtendedVille/PosteriorVariance.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [CKC25] S. Cortinovis, V. Kilian and F. Caron, *Confidence sequences with informative,
  bounded-influence priors*, arXiv:2506.22925v3.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 65, *Short answers to five questions of 2026 papers*, Section 5.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {π π' : Measure ℝ} {v : ℝ≥0}

/-- **A posterior variance at most `v` gives intervals** [EVR26, Note 65, Theorem 5.3]. For Gaussian
observations of variance `v` and a prior `π` on their mean, possibly of infinite mass, with a
marginal density `∫⁻ θ, gaussianPDF θ v z ∂π` that is finite for almost every `z`, suppose that the
variance of the posterior law given one observation is at most `v`, for every value of this
observation. Then the extended Ville set of every finite sample is an interval, at every level. -/
theorem ordConnected_extendedVilleSet_gaussianPDF_of_variance_le
    (hπ : ∀ᵐ z, ∫⁻ θ, gaussianPDF θ v z ∂π ≠ ∞) (h : ∀ x, Var[id; gaussianPosterior π v x] ≤ v)
    (α : ℝ≥0∞) (y : ι → ℝ) :
    (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α y).OrdConnected := by
  rcases eq_or_ne v 0 with rfl | hv
  · -- the densities are zero, so the calibration is zero and the set does not depend on the sample
    have h0 : extendedVilleSet volume (fun θ ↦ gaussianPDF θ 0) π α y = {_θ | α = 0} := by
      ext θ
      simp [extendedVilleCalibration_def]
    rw [h0]
    by_cases hα : α = 0 <;> simp [hα, ordConnected_univ, ordConnected_empty]
  have hfin := lintegral_gaussianPDF_mean_ne_top_of_ae hπ
  have := sfinite_of_lintegral_gaussianPDF_mean_ne_top hv (hfin 0)
  exact ordConnected_extendedVilleSet_gaussianPDF
    ((logConcave_lintegral_gaussianPDF_mean_iff_variance_le hv hfin).2 h) α y

/-- **The convolutions of a log-concave measure and of a measure carried by a short interval give
intervals** [EVR26, Note 65, Theorem 5.3]. For Gaussian observations of variance `v`, let the prior
on their mean be the convolution `π ∗ π'` of an s-finite measure `π`, possibly of infinite mass, and
of a finite measure `π'`. Suppose that `π` has the Prékopa–Leindler property at every weight
`0 ≤ t ≤ 1`, for instance that it has a log-concave density or is a Dirac mass, and that `π'` is
carried by an interval `[a, b]` of length at most twice the standard deviation `√v`. Then the
extended Ville set of every finite sample is an interval, at every level. -/
theorem ordConnected_extendedVilleSet_gaussianPDF_conv [SFinite π] [IsFiniteMeasure π'] {a b : ℝ}
    (hπ : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → π.HasPrekopaLeindler t) (hπ' : ∀ᵐ θ ∂π', θ ∈ Icc a b)
    (hab : b - a ≤ 2 * √v) (α : ℝ≥0∞) (y : ι → ℝ) :
    (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) (π ∗ π') α y).OrdConnected :=
  ordConnected_extendedVilleSet_gaussianPDF
    (logConcave_lintegral_gaussianPDF_mean_conv hπ
      (logConcave_lintegral_gaussianPDF_mean_of_ae_mem_Icc hπ' hab)) α y

end ProbabilityTheory
