/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The relative entropy to and from a measure with a density

Multiplying the reference measure `ν` by a density `f` subtracts `log f` from the log-likelihood
ratio `llr μ ν`. If `log f` is integrable under `μ`, this subtracts its integral from the relative
entropy `klIntegral μ ν`, with no condition on the masses. For a density `exp ∘ f`, the integral
is `∫ f ∂μ`.

For `μ = ν = Q`, the relative entropy from `Q` to the measure of density `exp ∘ f` with respect to
`Q` is `-∫ f ∂Q` for `klIntegral`. Mathlib's `klDiv` adds the difference of the masses, and is the
integral of the nonnegative function `exp f - 1 - f`. The two are equal if the measure of density
`exp ∘ f` has the mass of `Q`, in particular if both are probability measures.

In the other direction, the relative entropy `klDiv` from the measure of density `f` with respect
to `Q` to `Q` is the integral of `klFun ∘ f`.

## Main statements

* `ProbabilityTheory.klIntegral_withDensity_right`:
  `klIntegral μ (ν.withDensity f) = klIntegral μ ν - ∫ log f ∂μ`, for σ-finite measures and a
  density `f`, nonzero `μ`-almost everywhere, whose logarithm is `μ`-integrable.
* `ProbabilityTheory.klIntegral_withDensity_exp_right`: the case of a density `exp ∘ f`,
  `klIntegral μ (ν.withDensity (exp ∘ f)) = klIntegral μ ν - ∫ f ∂μ`.
* `InformationTheory.klDiv_withDensity_left_self`: for finite measures `Q` and `Q.withDensity f`,
  `klDiv (Q.withDensity f) Q = ∫⁻ klFun ∘ f ∂Q`.
* `InformationTheory.klDiv_withDensity_exp_right_self`: for a finite measure `Q` and `exp ∘ f`
  integrable, `klDiv Q (Q.withDensity (exp ∘ f)) = ∫⁻ (exp f - 1 - f) ∂Q`.
* `InformationTheory.coe_klDiv_withDensity_exp_right_self_of_measure_eq`: for a finite measure `Q`
  and `f` integrable, if the measure of density `exp ∘ f` has the mass of `Q`, then
  `klDiv Q (Q.withDensity (exp ∘ f)) = -∫ f ∂Q`.

## Implementation notes

`InformationTheory.coe_klDiv_withDensity_exp_right_self_of_measure_eq` is adapted from
`klDiv_withDensity_exp` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/WithDensityExp.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for probability measures.
`InformationTheory.klDiv_withDensity_left_self` is adapted from
`klDiv_withDensity_eq_lintegral_klFun` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/CondProduct.lean` in the same
repository, at the same commit.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- **The relative entropy to a measure with a density.** For σ-finite measures `μ`, `ν` and
`ν.withDensity f`, if the density `f` is nonzero `μ`-almost everywhere and `log f` is
`μ`-integrable, then `klIntegral μ (ν.withDensity f) = klIntegral μ ν - ∫ log f ∂μ`. The value `⊤`
of `klIntegral μ ν` is allowed. -/
theorem klIntegral_withDensity_right [SigmaFinite μ] [SigmaFinite ν] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f ν) [SigmaFinite (ν.withDensity f)] (hf_ne_zero : ∀ᵐ x ∂μ, f x ≠ 0)
    (h_int : Integrable (fun x ↦ Real.log (f x).toReal) μ) :
    klIntegral μ (ν.withDensity f) =
      klIntegral μ ν - ((∫ x, Real.log (f x).toReal ∂μ : ℝ) : EReal) := by
  by_cases h_ac : μ ≪ ν
  swap
  · rw [klIntegral_of_not_ac h_ac, klIntegral_of_not_ac fun h ↦ h_ac
      (h.trans (withDensity_absolutelyContinuous ν f)), EReal.top_sub_coe]
  have h_ac' : μ ≪ ν.withDensity f := fun s hs ↦ by
    rw [withDensity_apply_eq_zero' hf] at hs
    refine measure_mono_null_ae ?_ (h_ac hs)
    filter_upwards [hf_ne_zero] with x hx hxs using ⟨hx, hxs⟩
  have h_eq := llr_withDensity_ae_eq hf h_ac'
  by_cases h : Integrable (llr μ ν) μ
  · rw [klIntegral_of_ac_of_integrable h_ac' ((integrable_congr h_eq).2 (h.sub h_int)),
      klIntegral_of_ac_of_integrable h_ac h, integral_congr_ae h_eq, integral_sub h h_int,
      EReal.coe_sub]
  · -- the log-likelihood ratios differ by an integrable function, so neither is integrable
    have h' : ¬ Integrable (llr μ (ν.withDensity f)) μ := fun h' ↦ h <|
      (((integrable_congr h_eq).1 h').add h_int).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
    rw [klIntegral_of_not_integrable h, klIntegral_of_not_integrable h', EReal.top_sub_coe]

/-- **The relative entropy to a measure with a log-density.** For σ-finite measures `μ` and `ν`
and a `μ`-integrable function `f`, almost everywhere measurable for `ν`,
`klIntegral μ (ν.withDensity (exp ∘ f)) = klIntegral μ ν - ∫ f ∂μ`. -/
theorem klIntegral_withDensity_exp_right [SigmaFinite μ] [SigmaFinite ν] {f : Ω → ℝ}
    (hf : AEMeasurable f ν) (h_int : Integrable f μ) :
    klIntegral μ (ν.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) =
      klIntegral μ ν - ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have h_log (x : Ω) : Real.log (ENNReal.ofReal (Real.exp (f x))).toReal = f x := by
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  rw [klIntegral_withDensity_right (by fun_prop) (ae_of_all _ fun x ↦ by simp [Real.exp_pos])
    (by simpa only [h_log])]
  simp only [h_log]

end ProbabilityTheory

namespace InformationTheory

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {f : Ω → ℝ}

/-- **The relative entropy of a measure given by its density.** For a finite measure `Q` and an
almost everywhere measurable density `f` such that `Q.withDensity f` is finite, the relative entropy
`klDiv` from `Q.withDensity f` to `Q` is the integral of `klFun ∘ f`. -/
theorem klDiv_withDensity_left_self [IsFiniteMeasure Q] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f Q)
    [IsFiniteMeasure (Q.withDensity f)] :
    klDiv (Q.withDensity f) Q = ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂Q := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ Q hf] with x hx
  rw [hx]

/-- For a finite measure `Q` and a function `f` such that `exp ∘ f` is `Q`-integrable, the relative
entropy `klDiv` from `Q` to the measure of density `exp ∘ f` with respect to `Q` is the integral of
`exp f - 1 - f`. Both sides are infinite when `f` is not integrable. -/
theorem klDiv_withDensity_exp_right_self [IsFiniteMeasure Q]
    (hf : Integrable (fun x ↦ Real.exp (f x)) Q) :
    klDiv Q (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x) - 1 - f x) ∂Q := by
  have hfm : AEMeasurable f Q := Real.aemeasurable_of_aemeasurable_exp hf.aemeasurable
  have hexp : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (f x))) Q := by fun_prop
  have h_ne (x : Ω) : ENNReal.ofReal (Real.exp (f x)) ≠ 0 := by simp [Real.exp_pos]
  have : IsFiniteMeasure (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous' hexp (ae_of_all _ h_ne)),
    lintegral_withDensity_eq_lintegral_mul₀ hexp (by fun_prop)]
  refine lintegral_congr_ae ?_
  -- the density of `Q` with respect to the new measure is `exp (-f)`
  filter_upwards [Measure.rnDeriv_withDensity_right Q Q hexp (ae_of_all _ h_ne)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top), Q.rnDeriv_self] with x hx h1
  have h_exp : (Q.rnDeriv (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) x).toReal =
      Real.exp (-f x) := by
    rw [hx, h1, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.exp_neg]
  have h_mul : Real.exp (f x) * Real.exp (-f x) = 1 := by simp [← Real.exp_add]
  rw [Pi.mul_apply, h_exp, ← ENNReal.ofReal_mul (Real.exp_nonneg _), klFun_apply, Real.log_exp]
  congr 1
  linear_combination (-f x - 1) * h_mul

/-- **The relative entropy to a law with a log-density.** For a finite measure `Q` and a
`Q`-integrable function `f`, if the measure of density `exp ∘ f` with respect to `Q` has the mass of
`Q`, in particular if both are probability measures, then the relative entropy from `Q` to that
measure is `-∫ f ∂Q`. -/
theorem coe_klDiv_withDensity_exp_right_self_of_measure_eq [IsFiniteMeasure Q]
    (hf : Integrable f Q)
    (h_eq : Q univ = (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) univ) :
    (klDiv Q (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) : EReal) =
      ((-∫ x, f x ∂Q : ℝ) : EReal) := by
  have : IsFiniteMeasure (Q.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) :=
    ⟨h_eq ▸ measure_lt_top Q univ⟩
  rw [← klIntegral_eq_klDiv h_eq, klIntegral_withDensity_exp_right hf.aemeasurable hf,
    klIntegral_eq_klDiv rfl, klDiv_self]
  simp

end InformationTheory
