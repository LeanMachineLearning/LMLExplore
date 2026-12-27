/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.LogConcave

import LMLExplore.EValues.Confidence.ExtendedVille.Convex
import LMLExplore.Probability.Distributions.Gaussian.LogConcave

/-!
# The extended Ville sets of a Gaussian mean

For Gaussian observations of variance `v` and unknown mean, and a prior on the mean, possibly of
infinite mass, the extended Ville sets are those of the densities `θ ↦ gaussianPDF θ v` with respect
to the Lebesgue measure. They are a confidence sequence for the mean, and intervals if the marginal
density of one observation is log-concave [CKC25].

## Main statements

* `ProbabilityTheory.isConfSeq_extendedVilleSet_gaussianPDF`: for `v ≠ 0`, an adapted
  sequence of observations and an s-finite prior that is not zero and has an almost everywhere
  finite marginal density, the extended Ville sets of the first `n` observations, with `ℝ` at
  `n = 0`, are a confidence sequence for the mean `θ` of the laws under which the conditional law
  of every observation given the past is `gaussianReal θ v`.
* `ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF`: for an s-finite prior with a
  log-concave marginal density, the extended Ville sets are intervals, for every level and every
  finite sample.

## Implementation notes

`ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF` is adapted from
`EValuesResearch/Results/ExtendedVille/PosteriorVariance.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [CKC25] S. Cortinovis, V. Kilian and F. Caron, *Confidence sequences with informative,
  bounded-influence priors*, arXiv:2506.22925v3.
* [WR23] H. Wang and A. Ramdas, *The extended Ville's inequality for nonintegrable nonnegative
  supermartingales*, arXiv:2304.01163v3.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {v : ℝ≥0}
  {π : Measure ℝ} [SFinite π] [Fintype ι]

/-- **The extended Ville sets of a Gaussian mean are a confidence sequence** [CKC25, WR23]. Let the
variance `v` be positive and let `π` be an s-finite prior on the mean that is not zero, possibly of
infinite mass, with a marginal density `∫⁻ θ, gaussianPDF θ v z ∂π` that is finite for almost every
`z`. For an adapted sequence of observations, `X k` being `ℱ (k + 1)`-measurable for every `k`, the
extended Ville sets at level `α` of the first `n` observations, with `ℝ` at `n = 0`, are a
confidence sequence at level `α` for the mean `θ` of the laws under which the conditional law of
every observation given the past is `gaussianReal θ v`. -/
theorem isConfSeq_extendedVilleSet_gaussianPDF (hv : v ≠ 0) (hπ0 : π ≠ 0)
    (hπ : ∀ᵐ z, ∫⁻ θ, gaussianPDF θ v z ∂π ≠ ∞) (hX : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (α : ℝ≥0∞) :
    IsConfSeq (fun n ω ↦ if n = 0 then univ else
        extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α (initSeg n (X · ω))) ℱ
      (fun θ ↦ sequentialNull (fun _ _ ↦ {gaussianReal θ v}) X ℱ) α := by
  simp_rw [gaussianReal_of_var_ne_zero _ hv]
  refine isConfSeq_extendedVilleSet (by fun_prop) (fun θ ↦ (lintegral_gaussianPDF_eq_one θ hv).le)
    (fun θ₀ ↦ ?_) hX α
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hπ] with z hz
  -- the marginal density is positive, as the Gaussian density is and the prior is not zero
  refine ⟨fun h ↦ hπ0 ?_, hz⟩
  have hae : ∀ᵐ θ ∂π, gaussianPDF θ v z = 0 := (lintegral_eq_zero_iff (by fun_prop)).1 h
  simpa [(gaussianPDF_pos _ hv z).ne'] using hae

/-- **A log-concave marginal density gives intervals** [CKC25]. For Gaussian observations of
variance `v` and an s-finite prior `π` on their mean, possibly of infinite mass, such that the
marginal density `z ↦ ∫⁻ θ, gaussianPDF θ v z ∂π` of one observation is log-concave, the extended
Ville set of every finite sample is an interval, at every level. -/
theorem ordConnected_extendedVilleSet_gaussianPDF
    (hπ : TauCeti.LogConcave fun z ↦ ∫⁻ θ, gaussianPDF θ v z ∂π) (α : ℝ≥0∞) (y : ι → ℝ) :
    (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α y).OrdConnected := by
  have hf : Measurable (uncurry fun θ ↦ gaussianPDF θ v) := by fun_prop
  have hfc : TauCeti.LogConcave (uncurry fun θ ↦ gaussianPDF θ v) :=
    logConcave_uncurry_gaussianPDF v
  have h := convex_extendedVilleSet (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1)
    hf (fun _ _ ↦ gaussianPDF_ne_top) hfc hπ α y
  exact h.ordConnected

end ProbabilityTheory
