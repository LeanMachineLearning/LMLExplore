/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
import LMLExplore.EValues.Numeraire.MonotoneLikelihoodRatio

/-!
# The numeraire of a one-sided null in an exponential family

Let `ρ_η = ρ.expFamily T η` be the members of the exponential family of a measure `ρ` and a
measurable real statistic `T`, with densities `x ↦ exp (η T(x) - ψ(η))` with respect to `ρ`, where
`ψ = cgf T ρ` is the log-partition function. For a set `Θ₀` of real parameters with a greatest
element `θ₀`, and natural parameters `θ₀ ≤ θ₁`, the likelihood ratio of `ρ_θ₁` to `ρ_θ₀`,
`x ↦ exp ((θ₁ - θ₀) T(x) + ψ(θ₀) - ψ(θ₁))`, is the numeraire of the null `{ρ_η : η ∈ Θ₀}` under
the alternative `ρ_θ₁`, and the reverse information projection of `ρ_θ₁` on that null is `ρ_θ₀`
[LRR25, §5.5]. This is the exponential-family case of the families with a monotone likelihood
ratio [RW, Proposition 2.18]: the likelihood ratio of a parameter to the boundary of a one-sided
null is log-optimal.

The members `ρ_η` of natural parameters have the densities `x ↦ exp (η T(x) - ψ(η))` with respect
to `ρ`, which have a monotone likelihood ratio in `T`
(`ProbabilityTheory.hasMonotoneLikelihoodRatio_ofReal_exp`), and the other members are `0`. The
likelihood ratio is therefore an e-variable
(`ProbabilityTheory.HasMonotoneLikelihoodRatio.isEVar_div`), and a likelihood ratio against a
member of the null that is an e-variable is the numeraire
(`ProbabilityTheory.isNumeraire_of_ae_eq_rnDeriv`). The reverse information projection is the
measure of density the inverse of the numeraire with respect to `ρ_θ₁`
(`ProbabilityTheory.IsNumeraire.ripr_eq`), which is `ρ_θ₀`
(`MeasureTheory.Measure.withDensity_expFamily`). The paper assumes `ψ` differentiable and `Θ₀`
closed, which is not needed.

## Main statements

* `ProbabilityTheory.isEVar_expFamily_image`: for any upper bound `θ₀ ≤ θ₁` of `Θ₀`, the function
  `x ↦ exp ((θ₁ - θ₀) T(x) + ψ(θ₀) - ψ(θ₁))` is an e-variable for `{ρ_η : η ∈ Θ₀}`; when `θ₀` is
  a natural parameter, it is the likelihood ratio of `ρ_θ₁` to `ρ_θ₀`
  (`MeasureTheory.Measure.rnDeriv_expFamily`).
* `ProbabilityTheory.isNumeraire_expFamily_image`: when `θ₀` is the greatest element of `Θ₀`, it
  is the numeraire under `ρ_θ₁` [LRR25, §5.5].
* `ProbabilityTheory.ripr_expFamily_image`: the reverse information projection of `ρ_θ₁` on
  `{ρ_η : η ∈ Θ₀}` is `ρ_θ₀` [LRR25, §5.5].

## Implementation notes

The statements are adapted from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/
ExponentialFamily.lean` in `RemyDegenne/Larsson2025Numeraire` at commit `42b67fac04b5`, which
states the mirror image (a null with a least element, and an alternative below it) and proves the
e-variable property through the convexity of `ψ`. The proofs here derive it from the monotone
likelihood ratio of the family, and identify the numeraire as a likelihood ratio
(`MeasureTheory.Measure.rnDeriv_expFamily`) instead of through densities with respect to `ρ`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, §5.5.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Proposition 2.18.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ} {Θ₀ : Set ℝ}
  {θ₀ θ₁ : ℝ}

/-- For an upper bound `θ₀` of a set `Θ₀` of real parameters and a natural parameter `θ₁ ≥ θ₀`
of the exponential family of `ρ` and a measurable statistic `T`, the function
`x ↦ exp ((θ₁ - θ₀) T(x) + ψ(θ₀) - ψ(θ₁))` is an e-variable for the null `{ρ_η : η ∈ Θ₀}`, where
`ψ = cgf T ρ`. When `θ₀` is a natural parameter, it is the likelihood ratio of `ρ_θ₁` to `ρ_θ₀`
(`MeasureTheory.Measure.rnDeriv_expFamily`). -/
theorem isEVar_expFamily_image (hT : Measurable T) (hΘ₀ : θ₀ ∈ upperBounds Θ₀)
    (hθ₁ : θ₁ ∈ integrableExpSet T ρ) (hθ₀θ₁ : θ₀ ≤ θ₁) :
    IsEVar (fun x ↦ ENNReal.ofReal (exp ((θ₁ - θ₀) * T x + cgf T ρ θ₀ - cgf T ρ θ₁)))
      (ρ.expFamily T '' Θ₀) := by
  refine ⟨by fun_prop, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  -- Outside the natural parameters, `ρ_η = 0`.
  obtain hη_mem | hη_mem := em' (η ∈ integrableExpSet T ρ)
  · rw [Measure.expFamily_def, tilted_of_not_integrable hη_mem, lintegral_zero_measure]
    exact zero_le_one
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp
  -- `θ₀` lies between `η` and `θ₁`, hence is a natural parameter.
  have hθ₀ : θ₀ ∈ integrableExpSet T ρ :=
    convex_integrableExpSet.ordConnected.out hη_mem hθ₁ ⟨hΘ₀ hη, hθ₀θ₁⟩
  -- The members `ρ_η'` of natural parameters have the densities `x ↦ exp (η' T(x) - ψ(η'))`
  -- with respect to `ρ`, which have a monotone likelihood ratio in `T`.
  have := Measure.isProbabilityMeasure_expFamily hθ₀
  rw [Measure.expFamily_eq_withDensity hθ₀] at this
  have h := (hasMonotoneLikelihoodRatio_ofReal_exp T (cgf T ρ)).isEVar_div (μ := ρ) (s := {η})
    (by simp only [mem_singleton_iff, forall_eq]; fun_prop) (by fun_prop) (by fun_prop)
    (by rw [← Measure.expFamily_eq_withDensity hθ₁]; exact prob_le_one)
    (by rintro _ rfl; rw [← Measure.expFamily_eq_withDensity hη_mem]; exact prob_le_one)
    (by simpa using hΘ₀ hη) hθ₀θ₁ (fun _ ↦ by positivity) (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [image_singleton, ← Measure.expFamily_eq_withDensity hη_mem] at h
  -- The ratio of the densities of `ρ_θ₁` and `ρ_θ₀` is the likelihood ratio.
  convert h.lintegral_le_one rfl using 3 with x
  rw [← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]
  congr 2
  ring

/-- **The numeraire of a one-sided null in an exponential family** [LRR25, §5.5]. Let `θ₀` be the
greatest element of a set `Θ₀` of real parameters and `θ₁ ≥ θ₀`, with `θ₀` and `θ₁` natural
parameters of the exponential family of `ρ` and a measurable statistic `T`. The numeraire of the
null `{ρ_η : η ∈ Θ₀}` under `ρ_θ₁` is the likelihood ratio
`x ↦ exp ((θ₁ - θ₀) T(x) + ψ(θ₀) - ψ(θ₁))` of `ρ_θ₁` to `ρ_θ₀`, where `ψ = cgf T ρ`. -/
theorem isNumeraire_expFamily_image (hT : Measurable T) (hΘ₀ : IsGreatest Θ₀ θ₀)
    (hθ₀ : θ₀ ∈ integrableExpSet T ρ) (hθ₁ : θ₁ ∈ integrableExpSet T ρ) (hθ₀θ₁ : θ₀ ≤ θ₁) :
    IsNumeraire (fun x ↦ ENNReal.ofReal (exp ((θ₁ - θ₀) * T x + cgf T ρ θ₀ - cgf T ρ θ₁)))
      (ρ.expFamily T '' Θ₀) (ρ.expFamily T θ₁) := by
  have hX := isEVar_expFamily_image hT hΘ₀.2 hθ₁ hθ₀θ₁
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · rw [Measure.expFamily_zero_measure, isNumeraire_iff]
    exact ⟨hX, fun _ _ ↦ by simp⟩
  have := Measure.isProbabilityMeasure_expFamily (T := T) hθ₁
  exact isNumeraire_of_ae_eq_rnDeriv (by rintro _ ⟨η, -, rfl⟩; exact prob_le_one) hX
    (subset_effectiveSet ⟨θ₀, hΘ₀.1, rfl⟩)
    (Measure.expFamily_absolutelyContinuous_expFamily θ₁ hθ₀)
    (Measure.rnDeriv_expFamily hθ₀).symm

/-- **The reverse information projection on a one-sided null in an exponential family**
[LRR25, §5.5]. Under the hypotheses of `isNumeraire_expFamily_image`, the reverse information
projection of `ρ_θ₁` on `{ρ_η : η ∈ Θ₀}` is `ρ_θ₀`, the member of the greatest parameter of
`Θ₀`. -/
theorem ripr_expFamily_image (hT : Measurable T) (hΘ₀ : IsGreatest Θ₀ θ₀)
    (hθ₀ : θ₀ ∈ integrableExpSet T ρ) (hθ₁ : θ₁ ∈ integrableExpSet T ρ) (hθ₀θ₁ : θ₀ ≤ θ₁) :
    ripr (ρ.expFamily T θ₁) (ρ.expFamily T '' Θ₀) = ρ.expFamily T θ₀ := by
  rw [(isNumeraire_expFamily_image hT hΘ₀ hθ₀ hθ₁ hθ₀θ₁).ripr_eq
    (by rintro _ ⟨η, -, rfl⟩; exact prob_le_one), ← Measure.withDensity_expFamily hθ₀ hθ₁]
  -- The density of `ρ_θ₀` with respect to `ρ_θ₁` is the inverse of the likelihood ratio.
  congr 1 with x
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg]
  congr 2
  ring

end ProbabilityTheory
