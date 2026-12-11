/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Independence.Integration

/-!
# Lebesgue integrals of independent random variables

Mathlib's `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun` computes the
expectation of `∏ i ∈ s, X i` for an independent family `X`, assuming every `X i` measurable.
This file proves the same identity assuming measurability only of the factors `X i` with
`i ∈ s`. It also gives the Lebesgue integral version of Mathlib's
`ProbabilityTheory.Indep.setIntegral_eq_mul`: the integral of a function of `X` over an event
independent of `X` is the probability of the event times the expectation.

## Main statements

* `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun'`: for an independent family
  `X` whose factors in `s` are measurable, `∫⁻ ∏ i ∈ s, X i = ∏ i ∈ s, ∫⁻ X i`.
* `ProbabilityTheory.Indep.setLIntegral_eq_mul`: for `X` independent of a σ-algebra `m` and a set
  `A` of `m`, `∫⁻ ω in A, f (X ω) ∂μ = μ A * ∫⁻ ω, f (X ω) ∂μ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The expectation of a finite product of independent `ℝ≥0∞`-valued random variables is the
product of their expectations. Unlike `lintegral_prod_eq_prod_lintegral_of_indepFun`, only the
factors indexed by `s` need to be measurable. -/
theorem lintegral_prod_eq_prod_lintegral_of_indepFun' (s : Finset ι) {X : ι → Ω → ℝ≥0∞}
    (hX : iIndepFun X μ) (x_mea : ∀ i ∈ s, Measurable (X i)) :
    ∫⁻ ω, ∏ i ∈ s, X i ω ∂μ = ∏ i ∈ s, ∫⁻ ω, X i ω ∂μ := by
  simp_rw [← Finset.prod_coe_sort s]
  exact lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun i : s ↦ X i)
    (hX.precomp Subtype.val_injective) fun i ↦ x_mea i i.property

section SetLIntegral

variable {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧] {X : Ω → 𝓧} {A : Set Ω}

/-- If an almost everywhere measurable random variable `X` is independent of a sub-σ-algebra `m`
and `A` is a set in `m`, then `∫⁻ ω in A, f (X ω) ∂μ = μ A * ∫⁻ ω, f (X ω) ∂μ` for every
`f : 𝓧 → ℝ≥0∞` almost everywhere measurable for the law of `X`. -/
lemma Indep.setLIntegral_eq_mul (hm : m ≤ mΩ) {f : 𝓧 → ℝ≥0∞} (hA1 : Indep m (m𝓧.comap X) μ)
    (hX : AEMeasurable X μ) (hA : MeasurableSet[m] A) (hf : AEMeasurable f (μ.map X)) :
    ∫⁻ ω in A, f (X ω) ∂μ = μ A * ∫⁻ ω, f (X ω) ∂μ := by
  have hA' : MeasurableSet A := hm A hA
  have hAm : AEMeasurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)) μ :=
    (aemeasurable_indicator_const_iff 1).2 hA'.nullMeasurableSet
  calc ∫⁻ ω in A, f (X ω) ∂μ = ∫⁻ ω, A.indicator (fun _ ↦ 1) ω * f (X ω) ∂μ := by
        rw [← lintegral_indicator hA']
        congr with ω
        by_cases hω : ω ∈ A <;> simp [hω]
    _ = μ A * ∫⁻ ω, f (X ω) ∂μ := by
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (f := A.indicator fun _ ↦ 1)
          (g := fun ω ↦ f (X ω)) hAm (hf.comp_aemeasurable hX)
          ((hA1.indicator_indepFun 1 hA).comp₀ hAm hX aemeasurable_id hf),
          lintegral_indicator_const hA', one_mul]

end SetLIntegral

end ProbabilityTheory
