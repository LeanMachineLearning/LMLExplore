/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov
import LMLExplore.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Lebesgue integrals of independent random variables

Mathlib's `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun` computes the
expectation of `∏ i ∈ s, X i` for an independent family `X`, assuming every `X i` measurable.
This file proves the same identity assuming only that the factors `X i` with `i ∈ s` are almost
everywhere measurable. It also gives the Lebesgue integral version of Mathlib's
`ProbabilityTheory.Indep.setIntegral_eq_mul`: the integral of a function of `X` over an event
independent of `X` is the probability of the event times the expectation. For independent
identically distributed variables, the expectation of any real power of the product is the power of
an expectation, also when the variables take the values `0` and `∞`. With Markov's inequality, this
bounds the probability that the product is small.

## Main statements

* `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun'`: for an independent family
  `X` whose factors in `s` are almost everywhere measurable, `∫⁻ ∏ i ∈ s, X i = ∏ i ∈ s, ∫⁻ X i`.
* `ProbabilityTheory.Indep.setLIntegral_eq_mul`: for `X` independent of a σ-algebra `m` and a set
  `A` of `m`, `∫⁻ ω in A, f (X ω) ∂μ = μ A * ∫⁻ ω, f (X ω) ∂μ`.
* `ProbabilityTheory.iIndepFun.lintegral_prod_rpow`: for independent variables `X i` with the law of
  `Y` and every real `r`, `∫⁻ (∏ i ∈ s, X i) ^ r = (∫⁻ Y ^ r) ^ #s`.
* `ProbabilityTheory.iIndepFun.measure_prod_le_le_iInf`: for independent variables `X i` with the
  law of `Y` and `0 < b < ∞`, the probability that `∏ i ∈ s, X i` is at most `b` is at most
  `⨅ r ≥ 0, b ^ r * (∫⁻ Y ^ (-r)) ^ #s`.

## Implementation notes

The proofs of the last two statements are adapted from `EValuesResearch/Results/ErrorExponent.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The expectation of a finite product of independent `ℝ≥0∞`-valued random variables is the
product of their expectations. Unlike `lintegral_prod_eq_prod_lintegral_of_indepFun`, only the
factors indexed by `s` need to be measurable, and only almost everywhere. -/
theorem lintegral_prod_eq_prod_lintegral_of_indepFun' (s : Finset ι) {X : ι → Ω → ℝ≥0∞}
    (hX : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ) :
    ∫⁻ ω, ∏ i ∈ s, X i ω ∂μ = ∏ i ∈ s, ∫⁻ ω, X i ω ∂μ := by
  have hm (i : s) : AEMeasurable (X i) μ := hX_meas i i.property
  simp_rw [← Finset.prod_coe_sort s, lintegral_congr_ae (hm _).ae_eq_mk]
  rw [← lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    ((hX.precomp Subtype.val_injective).congr fun i ↦ (hm i).ae_eq_mk) fun i ↦ (hm i).measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (hm i).ae_eq_mk] with ω hω
  exact Finset.prod_congr rfl fun i _ ↦ hω i

/-- **The mean of a power of a product.** Let `X i` be independent with the law of `Y`, with values
in `[0, ∞]`. For every real `r`, the mean of `(∏ i ∈ s, X i) ^ r` is the power `#s` of the mean of
`Y ^ r`. For `r < 0` the power of a product is not the product of the powers if some factors are `0`
and others are `∞`; but if `Y = 0` with positive probability, both sides are infinite for nonempty
`s`. -/
theorem iIndepFun.lintegral_prod_rpow {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {X : ι → Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) Y μ ν) (s : Finset ι) (r : ℝ) :
    ∫⁻ ω, (∏ i ∈ s, X i ω) ^ r ∂μ = (∫⁻ ω, Y ω ^ r ∂ν) ^ s.card := by
  have hpow (i : ι) : ∫⁻ ω, X i ω ^ r ∂μ = ∫⁻ ω, Y ω ^ r ∂ν :=
    ((hident i).comp (u := fun x ↦ x ^ r) (by fun_prop)).lintegral_eq
  by_cases h : 0 ≤ r ∨ ∀ᵐ ω ∂ν, Y ω ≠ 0
  · -- the power of the product is the product of the powers
    have h1 : ∀ᵐ ω ∂μ, ∀ i ∈ s, 0 ≤ r ∨ X i ω ≠ 0 :=
      (Finset.eventually_all s).2 fun i _ ↦ h.elim (fun hr ↦ .of_forall fun _ ↦ .inl hr)
        fun h0 ↦ (((hident i).ae_ne_iff 0).2 h0).mono fun _ ↦ .inr
    have hae : (fun ω ↦ (∏ i ∈ s, X i ω) ^ r) =ᵐ[μ] fun ω ↦ ∏ i ∈ s, X i ω ^ r := by
      filter_upwards [h1] with ω hω
      by_cases hr : 0 ≤ r
      · exact (ENNReal.prod_rpow_of_nonneg hr).symm
      · exact (ENNReal.prod_rpow_of_ne_zero (fun i hi ↦ (hω i hi).resolve_left hr) r).symm
    rw [lintegral_congr_ae hae, lintegral_prod_eq_prod_lintegral_of_indepFun'
      (X := fun i ω ↦ X i ω ^ r) s (hX.comp (fun _ x ↦ x ^ r) fun _ ↦ by fun_prop)
      fun i _ ↦ (hident i).aemeasurable_fst.pow_const r]
    simp_rw [hpow, Finset.prod_const]
  · -- both sides are infinite, unless the product is empty
    push Not at h
    obtain ⟨hr, h0⟩ := h
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have := hX.isProbabilityMeasure
      simp
    have hYtop : ∫⁻ ω, Y ω ^ r ∂ν = ∞ := by
      by_contra hne
      exact h0 (ae_ne_zero_of_lintegral_rpow_ne_top (hident j).aemeasurable_snd hr hne)
    rw [hYtop, ENNReal.top_pow (Finset.card_ne_zero_of_mem hj)]
    by_contra hne
    have hprod := ae_ne_zero_of_lintegral_rpow_ne_top
      (s.aemeasurable_fun_prod fun i _ ↦ (hident i).aemeasurable_fst) hr hne
    exact h0 (((hident j).ae_ne_iff 0).1
      (hprod.mono fun ω hω ↦ Finset.prod_ne_zero_iff.1 hω j hj))

/-- **Markov's inequality for a product.** Let `X i` be independent with the law of `Y`, with values
in `[0, ∞]`. For `0 < b < ∞`, the probability that `∏ i ∈ s, X i` is at most `b` is at most
`⨅ r ≥ 0, b ^ r * (∫⁻ Y ^ (-r)) ^ #s`. -/
theorem iIndepFun.measure_prod_le_le_iInf {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {X : ι → Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) Y μ ν) {b : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ∞) (s : Finset ι) :
    μ {ω | ∏ i ∈ s, X i ω ≤ b} ≤ ⨅ r : ℝ≥0, b ^ (r : ℝ) * (∫⁻ ω, Y ω ^ (-(r : ℝ)) ∂ν) ^ s.card := by
  refine le_iInf fun r ↦ ?_
  rw [← hX.lintegral_prod_rpow hident]
  exact measure_le_le_rpow_mul_lintegral_rpow_neg
    (s.aemeasurable_fun_prod fun i _ ↦ (hident i).aemeasurable_fst) hb0 hb r.coe_nonneg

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
