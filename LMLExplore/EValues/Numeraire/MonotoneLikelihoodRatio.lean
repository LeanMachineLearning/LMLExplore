/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.Probability.MonotoneLikelihoodRatio

/-!
# The numeraire under a monotone likelihood ratio

Let `P_i = μ.withDensity (p i)`, `i : ι`, be measures whose densities have a monotone likelihood
ratio in a statistic `t`. For a null `{P_i : i ∈ s}` of measures of mass at most one with
greatest parameter `i₀`, such as `s = Set.Iic i₀`, and `i₀ ≤ i₁`, with `P_i₀` and `P_i₁`
probability measures and `p i₀` positive and finite, the likelihood ratio `p i₁ / p i₀` is an
e-variable for the null, and it is the numeraire of the null under `P_i₁` [RW, Proposition 2.18]:
the likelihood ratio of a parameter to the boundary of a one-sided null is log-optimal.

The likelihood ratio `p i₁ / p i₀` varies monotonically with `t`, so its expectation under a member
`P_i`, `i ≤ i₀`, of the null is at most its expectation `1` under `P_i₀`, by stochastic dominance
(`ProbabilityTheory.lintegral_mul_mul_lintegral_le_of_monovary`). A ratio of densities against a
member of the null that is an e-variable is the numeraire
(`ProbabilityTheory.isNumeraire_div_of_withDensity_mem_effectiveSet`).

## Main statements

* `ProbabilityTheory.HasMonotoneLikelihoodRatio.isEVar_div`: for an upper bound `i₀ ≤ i₁` of `s`,
  the likelihood ratio `p i₁ / p i₀` is an e-variable for the null `{P_i : i ∈ s}`.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.isNumeraire_div`: when `i₀` is the greatest element
  of `s`, it is the numeraire of the null under `P_i₁` [RW, Proposition 2.18].

## Implementation notes

The statements are adapted from
`Grunwald2024Safe/ForLMLExplore/EValues/Numeraire/MonotoneLikelihoodRatio.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `e8c8a9c4eb2b`, which assumes every `P_i` to be a
probability measure and `μ` to be σ-finite. The exponential-family case is
`ProbabilityTheory.isNumeraire_expFamily_image` (in
`LMLExplore.EValues.Numeraire.ExponentialFamily`), proved through the convexity of the
log-partition function.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.HasMonotoneLikelihoodRatio

variable {ι 𝓨 α : Type*} [PartialOrder ι] [LinearOrder α] {m𝓨 : MeasurableSpace 𝓨}
  {μ : Measure 𝓨} {p : ι → 𝓨 → ℝ≥0∞} {t : 𝓨 → α} {s : Set ι} {i₀ i₁ : ι}

/-- **The likelihood ratio to the boundary of a one-sided null is an e-variable**
[GdHK24, proof of Proposition 3]. Let the densities `p i` have a monotone likelihood ratio, let
`μ.withDensity (p i)` have mass at most one for `i ∈ s` and for `i₁`, and let
`μ.withDensity (p i₀)` be a probability measure with `p i₀` positive and finite. If `i₀` is an
upper bound of `s` and `i₀ ≤ i₁`, the likelihood ratio `p i₁ / p i₀` is an e-variable for the
null `{μ.withDensity (p i) : i ∈ s}`. -/
theorem isEVar_div (h : HasMonotoneLikelihoodRatio p t) (hp : ∀ i ∈ s, AEMeasurable (p i) μ)
    (hp₀ : Measurable (p i₀)) (hp₁ : Measurable (p i₁))
    [IsProbabilityMeasure (μ.withDensity (p i₀))] (hp₁_le : μ.withDensity (p i₁) univ ≤ 1)
    (hs : ∀ i ∈ s, μ.withDensity (p i) univ ≤ 1) (hs₀ : i₀ ∈ upperBounds s) (h01 : i₀ ≤ i₁)
    (hp_zero : ∀ y, p i₀ y ≠ 0) (hp_top : ∀ y, p i₀ y ≠ ∞) :
    IsEVar (fun y ↦ p i₁ y / p i₀ y) ((fun i ↦ μ.withDensity (p i)) '' s) := by
  have h_meas : Measurable fun y ↦ p i₁ y / p i₀ y := hp₁.div hp₀
  have h_mass (i : ι) : μ.withDensity (p i) univ = ∫⁻ y, p i y ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ⟨h_meas, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  -- Stochastic dominance between `μ.withDensity (p i)` and `μ.withDensity (p i₀)`.
  have h_dom := lintegral_mul_mul_lintegral_le_of_monovary (hp i hi) hp₀.aemeasurable
    (fun _ _ ↦ h.mul_le_mul (hs₀ hi)) h_meas.aemeasurable (h.monovary_div h01 hp_zero hp_top)
  -- Under `μ.withDensity (p i₀)`, the likelihood ratio has expectation `∫⁻ p i₁ ∂μ ≤ 1`.
  have h_one : ∫⁻ y, p i₀ y * (p i₁ y / p i₀ y) ∂μ = ∫⁻ y, p i₁ y ∂μ :=
    lintegral_congr fun y ↦ ENNReal.mul_div_cancel (hp_zero y) (hp_top y)
  rw [← h_mass, measure_univ, mul_one, h_one] at h_dom
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hp i hi) h_meas.aemeasurable]
  simp only [Pi.mul_apply]
  calc ∫⁻ y, p i y * (p i₁ y / p i₀ y) ∂μ
  _ ≤ (∫⁻ y, p i₁ y ∂μ) * ∫⁻ y, p i y ∂μ := h_dom
  _ ≤ 1 * 1 := by
    rw [← h_mass, ← h_mass]
    exact mul_le_mul' hp₁_le (hs i hi)
  _ = 1 := mul_one 1

/-- **The numeraire under a monotone likelihood ratio** [RW, Proposition 2.18]. Let the densities
`p i` have a monotone likelihood ratio, let `μ.withDensity (p i)` have mass at most one for
`i ∈ s`, and let `μ.withDensity (p i₀)` and `μ.withDensity (p i₁)` be probability measures with
`p i₀` positive and finite. If `i₀` is the greatest element of `s`, for instance `s = Set.Iic i₀`,
and `i₀ ≤ i₁`, the likelihood ratio `p i₁ / p i₀` is the numeraire of the null
`{μ.withDensity (p i) : i ∈ s}` under `μ.withDensity (p i₁)`. -/
theorem isNumeraire_div (h : HasMonotoneLikelihoodRatio p t)
    (hp : ∀ i ∈ s, AEMeasurable (p i) μ) (hp₀ : Measurable (p i₀)) (hp₁ : Measurable (p i₁))
    [IsProbabilityMeasure (μ.withDensity (p i₀))] [IsProbabilityMeasure (μ.withDensity (p i₁))]
    (hs : ∀ i ∈ s, μ.withDensity (p i) univ ≤ 1) (hs₀ : IsGreatest s i₀) (h01 : i₀ ≤ i₁)
    (hp_zero : ∀ y, p i₀ y ≠ 0) (hp_top : ∀ y, p i₀ y ≠ ∞) :
    IsNumeraire (fun y ↦ p i₁ y / p i₀ y) ((fun i ↦ μ.withDensity (p i)) '' s)
      (μ.withDensity (p i₁)) :=
  isNumeraire_div_of_withDensity_mem_effectiveSet (by rintro _ ⟨i, hi, rfl⟩; exact hs i hi)
    hp₁.aemeasurable (subset_effectiveSet ⟨i₀, hs₀.1, rfl⟩) (ae_of_all _ hp_zero)
    (h.isEVar_div hp hp₀ hp₁ prob_le_one hs hs₀.2 h01 hp_zero hp_top)

end ProbabilityTheory.HasMonotoneLikelihoodRatio
