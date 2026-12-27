/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Relative entropies and integrals of densities

Three facts on the relative entropy `klIntegral μ ν` and the density `dμ/dν`.

* For σ-finite measures, if `klIntegral μ ν` and `klIntegral μ ρ` are finite, their difference is
  the integral of `log (dρ/dν)` under `μ`. The measure `ρ` does not have to be absolutely continuous
  with respect to `ν`, by contrast with `ProbabilityTheory.klIntegral_withDensity_right`.
* Under the same assumptions, the negative part of `log (dρ/dν)`, as an extended real, has a finite
  integral under `μ`.
* If `μ ≪ ν` are finite measures and `dμ/dν` is square integrable for `ν`, then `klIntegral μ ν` is
  finite.

## Main statements

* `ProbabilityTheory.integrable_log_rnDeriv_of_klIntegral_ne_top`: for σ-finite measures with
  `klIntegral μ ν` and `klIntegral μ ρ` finite, the integrability of `log (dρ/dν)` under `μ`.
* `ProbabilityTheory.integral_log_rnDeriv_eq_toReal_klIntegral_sub`: under the same assumptions,
  the difference of the two relative entropies.
* `ProbabilityTheory.lintegral_toENNReal_log_inv_min_one_rnDeriv_ne_top`: under the same
  assumptions, the finite integral under `μ` of the negative part of `log (dρ/dν)`.
* `ProbabilityTheory.klIntegral_ne_top_of_lintegral_rnDeriv_sq_ne_top`: for finite measures
  `μ ≪ ν`, a square integrable density gives a finite relative entropy.

## Implementation notes

The difference of two relative entropies is adapted from `klIntegral_eq_add_integral_log_rnDeriv` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/GeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for finite measures.
`ProbabilityTheory.lintegral_toENNReal_log_inv_min_one_rnDeriv_ne_top` is adapted from the lemma of
the same name in `EValuesResearch/ForLMLExplore/EValues/KLInf/Truncation.lean` of
`RemyDegenne/evalues_research` (commit `6db2ef6`), stated there for finite measures.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- For σ-finite measures, if the relative entropies from `μ` to `ν` and to `ρ` are finite, the
logarithm of the density of `ρ` with respect to `ν` is `μ`-integrable. -/
theorem integrable_log_rnDeriv_of_klIntegral_ne_top {ρ : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] (hν : klIntegral μ ν ≠ ⊤) (hρ : klIntegral μ ρ ≠ ⊤) :
    Integrable (fun x ↦ Real.log (ρ.rnDeriv ν x).toReal) μ :=
  (integrable_congr (llr_ae_eq_llr_sub_llr (absolutelyContinuous_of_klIntegral_ne_top hν)
    (absolutelyContinuous_of_klIntegral_ne_top hρ))).2
    ((integrable_llr_of_klIntegral_ne_top hν).sub (integrable_llr_of_klIntegral_ne_top hρ))

/-- **The difference of two relative entropies.** For σ-finite measures with `klIntegral μ ν` and
`klIntegral μ ρ` finite, the integral under `μ` of the logarithm of the density of `ρ` with respect
to `ν` is `klIntegral μ ν - klIntegral μ ρ`. The measure `ρ` may have a part singular with respect
to `ν`. -/
theorem integral_log_rnDeriv_eq_toReal_klIntegral_sub {ρ : Measure Ω} [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite ρ] (hν : klIntegral μ ν ≠ ⊤) (hρ : klIntegral μ ρ ≠ ⊤) :
    ∫ x, Real.log (ρ.rnDeriv ν x).toReal ∂μ =
      (klIntegral μ ν).toReal - (klIntegral μ ρ).toReal := by
  have hμν := absolutelyContinuous_of_klIntegral_ne_top hν
  have hμρ := absolutelyContinuous_of_klIntegral_ne_top hρ
  have hiν := integrable_llr_of_klIntegral_ne_top hν
  have hiρ := integrable_llr_of_klIntegral_ne_top hρ
  rw [← llr_def, klIntegral_of_ac_of_integrable hμν hiν, klIntegral_of_ac_of_integrable hμρ hiρ,
    integral_congr_ae (llr_ae_eq_llr_sub_llr hμν hμρ), integral_sub hiν hiρ,
    EReal.toReal_coe, EReal.toReal_coe]

/-- For σ-finite measures, if the relative entropies from `μ` to `ν` and to `ρ` are finite, the
negative part of the logarithm of the density of `ρ` with respect to `ν` has a finite integral under
`μ`. -/
theorem lintegral_toENNReal_log_inv_min_one_rnDeriv_ne_top {ρ : Measure Ω} [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite ρ] (hν : klIntegral μ ν ≠ ⊤) (hρ : klIntegral μ ρ ≠ ⊤) :
    ∫⁻ x, (ENNReal.log (min 1 (ρ.rnDeriv ν x))⁻¹).toENNReal ∂μ ≠ ⊤ := by
  have hint := (integrable_log_rnDeriv_of_klIntegral_ne_top hν hρ).neg
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono_ae ?_)
  filter_upwards [Measure.ae_toReal_rnDeriv_pos (absolutelyContinuous_of_klIntegral_ne_top hρ)
    (absolutelyContinuous_of_klIntegral_ne_top hν)] with x hx
  rcases le_total 1 (ρ.rnDeriv ν x) with h | h
  · simp [h]
  · rw [min_eq_right h, ENNReal.log_inv, ENNReal.log_pos_real' hx, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, Pi.neg_apply]

/-- **A square integrable density gives a finite relative entropy.** For finite measures with
`μ ≪ ν`, if the density of `μ` with respect to `ν` is square integrable for `ν`, then
`klIntegral μ ν` is finite. -/
theorem klIntegral_ne_top_of_lintegral_rnDeriv_sq_ne_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h_ac : μ ≪ ν) (h : ∫⁻ x, μ.rnDeriv ν x ^ 2 ∂ν ≠ ∞) : klIntegral μ ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ennreal_eq_top_iff.not.2 h) ?_
  calc klIntegral μ ν
  _ = ∫ᵉ x, ENNReal.log (μ.rnDeriv ν x) ∂μ := klIntegral_eq_eintegral_log_rnDeriv h_ac
  _ ≤ ∫ᵉ x, (μ.rnDeriv ν x : EReal) ∂μ := eintegral_mono fun x ↦
    (ENNReal.log_le_sub_one _).trans (by
      simpa using EReal.sub_le_sub le_rfl (zero_le_one (α := EReal)))
  _ = ((∫⁻ x, μ.rnDeriv ν x ^ 2 ∂ν : ℝ≥0∞) : EReal) := by
    simp only [eintegral_coe_ennreal, pow_two,
      lintegral_rnDeriv_mul h_ac (Measure.measurable_rnDeriv μ ν).aemeasurable]

end ProbabilityTheory
