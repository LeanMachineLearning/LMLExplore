/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral

/-!
# Relative entropies and integrals of densities

Two facts on the relative entropy `klIntegral μ ν` and the density `dμ/dν`.

* If `klIntegral μ ν` and `klIntegral μ ρ` are finite, their difference is the integral of
  `log (dρ/dν)` under `μ`. The measure `ρ` does not have to be absolutely continuous with respect
  to `ν`, by contrast with `ProbabilityTheory.klIntegral_withDensity_right`.
* If `dμ/dν` is square integrable for a finite measure `ν`, then `klIntegral μ ν` is finite.

## Main statements

* `ProbabilityTheory.integrable_log_rnDeriv_of_klIntegral_ne_top`: the integrability of
  `log (dρ/dν)`.
* `ProbabilityTheory.integral_log_rnDeriv_eq_toReal_klIntegral_sub`: the difference of two relative
  entropies.
* `ProbabilityTheory.klIntegral_ne_top_of_lintegral_rnDeriv_sq_ne_top`: a square integrable density
  gives a finite relative entropy.

## Implementation notes

The difference of two relative entropies is adapted from `klIntegral_eq_add_integral_log_rnDeriv` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/GeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for finite measures.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- If `μ` is absolutely continuous with respect to `ν` and to `ρ`, the logarithm of the density of
`ρ` with respect to `ν` is `μ`-almost everywhere the difference of the log-likelihood ratios. -/
private lemma log_rnDeriv_ae_eq_llr_sub_llr {ρ : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] (hν : μ ≪ ν) (hρ : μ ≪ ρ) :
    (fun x ↦ Real.log (ρ.rnDeriv ν x).toReal) =ᵐ[μ] fun x ↦ llr μ ν x - llr μ ρ x := by
  filter_upwards [hν.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ν) hρ), Measure.rnDeriv_pos hν,
    hν.ae_le (Measure.rnDeriv_ne_top μ ν)] with x h1 h2 h3
  rw [Pi.mul_apply] at h1
  rw [← h1] at h2 h3
  have h4 : (μ.rnDeriv ρ x).toReal ≠ 0 ∧ (ρ.rnDeriv ν x).toReal ≠ 0 := by
    rw [← mul_ne_zero_iff, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_ne_zero.2 ⟨h2.ne', h3⟩
  simp only [llr_def]
  rw [← h1, ENNReal.toReal_mul, Real.log_mul h4.1 h4.2, add_sub_cancel_left]

/-- If the relative entropies from `μ` to `ν` and to `ρ` are finite, the logarithm of the density of
`ρ` with respect to `ν` is `μ`-integrable. -/
theorem integrable_log_rnDeriv_of_klIntegral_ne_top {ρ : Measure Ω} [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] (hν : klIntegral μ ν ≠ ⊤) (hρ : klIntegral μ ρ ≠ ⊤) :
    Integrable (fun x ↦ Real.log (ρ.rnDeriv ν x).toReal) μ :=
  (integrable_congr (log_rnDeriv_ae_eq_llr_sub_llr (absolutelyContinuous_of_klIntegral_ne_top hν)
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
  rw [klIntegral_of_ac_of_integrable hμν hiν, klIntegral_of_ac_of_integrable hμρ hiρ,
    integral_congr_ae (log_rnDeriv_ae_eq_llr_sub_llr hμν hμρ), integral_sub hiν hiρ,
    EReal.toReal_coe, EReal.toReal_coe]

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
