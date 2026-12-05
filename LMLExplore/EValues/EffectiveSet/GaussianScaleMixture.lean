/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.Probability.Distributions.Gaussian.ScaleMixture
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Scale mixtures of Gaussian laws in the effective null

The effective null of a null hypothesis `S` contains every mixture of its members over a measure of
mass at most one (`ProbabilityTheory.comp_mem_effectiveSet`). So if it contains the Gaussian laws
`𝒩(x₀, v)` of a given mean `x₀` and every variance `v > 0` (for instance if `S` contains them),
it contains their scale mixtures `(fun τ ↦ 𝒩(x₀, 1 / τ)) ∘ₘ μ` over the measures `μ` of mass at
most one carried by `(0, ∞)`. In particular it contains Student's law with `ν > 0` degrees of
freedom (when `x₀ = 0`) and the Cauchy law of location `x₀` and any scale `γ > 0`, which are such
mixtures over Gamma laws (`LMLExplore.Probability.Distributions.Gaussian.ScaleMixture`). Under
these laws, no e-variable for `S` has an expected value above one.

[LRR25, Example 4.9] places the standard Cauchy law in the effective null of the finite Gaussian
mixtures by approximating it with finite mixtures; the mixture representation gives this
directly, for every location and scale.

## Main statements

* `ProbabilityTheory.comp_gaussianReal_mem_effectiveSet`: the scale mixtures of Gaussian laws are in
  the effective null.
* `ProbabilityTheory.studentTMeasure_mem_effectiveSet`: Student's laws are in the effective null of
  every null whose effective null contains the centred Gaussian laws of positive variance.
* `ProbabilityTheory.cauchyMeasure_mem_effectiveSet`: the Cauchy laws of location `x₀` are in the
  effective null of every null whose effective null contains the Gaussian laws of mean `x₀` and
  positive variance [LRR25, Example 4.9].

## Implementation notes

The Cauchy statement is adapted from the discussion of [LRR25, Example 4.9] in
`Larsson2025Numeraire/ForLMLExplore/Probability/Distributions/Cauchy.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `d4a60a9`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {S : Set (Measure ℝ)} {x₀ : ℝ}

/-- **Scale mixtures of Gaussian laws are in the effective null.** If the effective null of `S`
contains the Gaussian laws of mean `x₀` and every positive variance, it contains the mixture of
the Gaussian laws `𝒩(x₀, 1 / τ)` over every measure `μ` of mass at most one under which `τ > 0`
almost everywhere. -/
theorem comp_gaussianReal_mem_effectiveSet
    (hS : ∀ v : ℝ≥0, v ≠ 0 → gaussianReal x₀ v ∈ effectiveSet S) {μ : Measure ℝ}
    (hμ : μ Set.univ ≤ 1) (hμ_pos : ∀ᵐ τ ∂μ, 0 < τ) :
    (fun τ ↦ gaussianReal x₀ τ⁻¹.toNNReal) ∘ₘ μ ∈ effectiveSet S := by
  have h := comp_mem_effectiveSet (κ := ⟨_, measurable_gaussianReal_inv_toNNReal x₀⟩) hμ
    (hμ_pos.mono fun τ hτ ↦ hS _ (by simpa using hτ))
  rwa [Kernel.coe_mk] at h

/-- **Student's laws are in the effective null.** If the effective null of `S` contains the
centred Gaussian laws of every positive variance, it contains Student's law with `ν > 0` degrees
of freedom. -/
theorem studentTMeasure_mem_effectiveSet
    (hS : ∀ v : ℝ≥0, v ≠ 0 → gaussianReal 0 v ∈ effectiveSet S) {ν : ℝ} (hν : 0 < ν) :
    TauCeti.Probability.studentTMeasure ν ∈ effectiveSet S := by
  have := isProbabilityMeasure_gammaMeasure (half_pos hν) (half_pos hν)
  rw [studentTMeasure_eq_comp_gaussianReal hν]
  exact comp_gaussianReal_mem_effectiveSet hS prob_le_one
    (TauCeti.Probability.ae_pos_gammaMeasure _ _)

/-- **The Cauchy laws are in the effective null** [LRR25, Example 4.9]. If the effective null of
`S` contains the Gaussian laws of mean `x₀` and every positive variance, it contains the Cauchy law
of location `x₀` and scale `γ ≠ 0`. -/
theorem cauchyMeasure_mem_effectiveSet
    (hS : ∀ v : ℝ≥0, v ≠ 0 → gaussianReal x₀ v ∈ effectiveSet S) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    cauchyMeasure x₀ γ ∈ effectiveSet S := by
  have := isProbabilityMeasure_gammaMeasure one_half_pos (by positivity : 0 < (γ : ℝ) ^ 2 / 2)
  rw [cauchyMeasure_eq_comp_gaussianReal x₀ hγ]
  exact comp_gaussianReal_mem_effectiveSet hS prob_le_one
    (TauCeti.Probability.ae_pos_gammaMeasure _ _)

end ProbabilityTheory
