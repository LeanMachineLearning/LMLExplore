/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
import LMLExplore.Analysis.Convex.Slope
import LMLExplore.Probability.Moments.IntegrableExpMul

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

The likelihood ratio has mean `exp (ψ(η + θ₁ - θ₀) - ψ(η) + ψ(θ₀) - ψ(θ₁))` under `ρ_η`, which is
at most `1` by the convexity of `ψ` (`ProbabilityTheory.convexOn_cgf`), since `η ≤ θ₀ ≤ θ₁`. It is
therefore an e-variable, and a likelihood ratio against a member of the null that is an
e-variable is the numeraire (`ProbabilityTheory.isNumeraire_of_ae_eq_rnDeriv`). The paper assumes
`ψ` differentiable and `Θ₀` closed, which is not needed.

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
states the mirror image (a null with a least element, and an alternative below it). The proofs here
identify the numeraire as a likelihood ratio (`MeasureTheory.Measure.rnDeriv_expFamily`) instead
of through densities with respect to `ρ`.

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
  have hηθ₀ : η ≤ θ₀ := hΘ₀ hη
  -- Outside the natural parameters, `ρ_η = 0`.
  obtain hη_mem | hη_mem := em' (η ∈ integrableExpSet T ρ)
  · rw [Measure.expFamily_def, tilted_of_not_integrable hη_mem, lintegral_zero_measure]
    exact zero_le_one
  -- `η + (θ₁ - θ₀)` lies between `η` and `θ₁`, hence is a natural parameter.
  have hmem : η + (θ₁ - θ₀) ∈ integrableExpSet T ρ :=
    convex_integrableExpSet.ordConnected.out hη_mem hθ₁ ⟨by linarith, by linarith⟩
  have h_int : Integrable (fun x ↦ exp ((θ₁ - θ₀) * T x)) (ρ.expFamily T η) :=
    (Measure.integrable_exp_mul_expFamily_iff hη_mem).2 hmem
  -- The mean of the likelihood ratio under `ρ_η` is
  -- `mgf T ρ_η (θ₁ - θ₀) * exp (ψ(θ₀) - ψ(θ₁))`.
  simp_rw [add_sub_assoc, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal h_int
    (ae_of_all _ fun _ ↦ (exp_pos _).le), ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦
      (exp_pos _).le), ENNReal.ofReal_le_one]
  -- `∫ x, exp ((θ₁ - θ₀) * T x) ∂ρ_η` is by definition `mgf T ρ_η (θ₁ - θ₀)`.
  refine (mul_le_mul_of_nonneg_right Measure.mgf_expFamily_le_exp_cgf_sub (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_one_iff]
  -- By convexity, `ψ(θ₀) + ψ(η + (θ₁ - θ₀)) ≤ ψ(η) + ψ(θ₁)`.
  have h := convexOn_cgf.map_add_map_le_map_add_map hη_mem hθ₁ hηθ₀ hθ₀θ₁
    (b := η + (θ₁ - θ₀)) (by ring)
  linarith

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
  have hS : ∀ P ∈ ρ.expFamily T '' Θ₀, P univ ≤ 1 := by
    rintro _ ⟨η, -, rfl⟩
    exact prob_le_one
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · rw [(isNumeraire_expFamily_image hT hΘ₀ hθ₀ hθ₁ hθ₀θ₁).ripr_eq hS]
    simp [Measure.expFamily_zero_measure]
  have := Measure.isProbabilityMeasure_expFamily (T := T) hθ₁
  refine ripr_eq_of_isEVar_rnDeriv hS (subset_effectiveSet ⟨θ₀, hΘ₀.1, rfl⟩)
    (Measure.expFamily_absolutelyContinuous_expFamily θ₁ hθ₀)
    (Measure.expFamily_absolutelyContinuous_expFamily θ₀ hθ₁) ?_
  -- The likelihood ratio of `ρ_θ₁` to `ρ_θ₀` is quasi-surely the e-variable of
  -- `isEVar_expFamily_image`, since every `ρ_η` is absolutely continuous with respect to `ρ_θ₁`.
  refine (isEVar_expFamily_image hT hΘ₀.2 hθ₁ hθ₀θ₁).congr_quasiSure (by fun_prop)
    (eventuallyEq_quasiSure_iff.2 ?_)
  rintro _ ⟨η, -, rfl⟩
  exact (Measure.expFamily_absolutelyContinuous_expFamily η hθ₁).ae_eq
    (Measure.rnDeriv_expFamily hθ₀).symm

end ProbabilityTheory
