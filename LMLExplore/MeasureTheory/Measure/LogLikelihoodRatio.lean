/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Log-likelihood ratios: mean absolute value, extended logarithm, change of reference and products

For a σ-finite `μ` and a finite `ν` with `μ ≪ ν` and `llr μ ν` integrable under `μ`, the mean
under `μ` of `|llr μ ν|` is at most the mean of `llr μ ν` plus twice the mass of `ν`: the
negative part of `llr μ ν` is the positive part of `log (dν/dμ)`, which is at most `dν/dμ`, of
mean at most the mass of `ν`. For probability measures, the mean of `|llr μ ν|` is at most
`(klDiv μ ν).toReal + 2`: a bound on the relative entropy controls the whole log-likelihood
ratio in `L¹`, not only its mean.

For an s-finite `μ` with `μ ≪ ν`, the log-likelihood ratio `llr μ ν` decreases when `ν` increases,
below a σ-finite measure. For a finite `ν`, its negative part has a finite mean under `μ`, so that
it is integrable as soon as it is at most an integrable function. Both statements only need a
Lebesgue decomposition of `μ` with respect to the larger, respectively the finite, reference
measure, which every s-finite measure has.

For `μ ≪ ν`, the log-likelihood ratio, as an extended real, is `μ`-almost everywhere the extended
logarithm `ENNReal.log` of the Radon-Nikodym derivative, which is how expected logarithms of
likelihood ratios are written in the theory of e-values.

If `μ` is absolutely continuous with respect to `ν` and `ρ`, then `llr ρ ν` is `μ`-almost everywhere
the difference `llr μ ν - llr μ ρ`, although `ρ` may have a part singular with respect to `ν`.

Against a measure `ν.withDensity f` with a density, the log-likelihood ratio of `μ` is that
against `ν` minus `log f`, `μ`-almost everywhere, by Tau Ceti's chain rule `TauCeti.llr_add_llr`.

Where the log-likelihood ratio is at most `a`, the measure `μ ≪ ν` is at most `exp a • ν`, and the
log-likelihood ratio of two finite products is the sum of those of the factors.

## Main statements

* `MeasureTheory.integral_abs_llr_le`: for a σ-finite `μ` and a finite `ν` with `μ ≪ ν` and
  `llr μ ν` integrable under `μ`, `∫ x, |llr μ ν x| ∂μ ≤ ∫ x, llr μ ν x ∂μ + 2 * ν.real univ`.
* `MeasureTheory.llr_anti_right`: `llr μ ν' ≤ llr μ ν`, `μ`-almost everywhere, when `μ ≪ ν ≤ ν'`
  with `ν'` σ-finite, for a `μ` that has a Lebesgue decomposition with respect to `ν'`.
* `MeasureTheory.integrable_llr_of_ae_le`: for a finite `ν` with `μ ≪ ν` and with respect to which
  `μ` has a Lebesgue decomposition, `llr μ ν` is integrable under `μ` when it is `μ`-almost
  everywhere at most an integrable function.
* `MeasureTheory.coe_llr_ae_eq_log_rnDeriv`: `llr μ ν = ENNReal.log (μ.rnDeriv ν)` in `EReal`,
  `μ`-almost everywhere, when `μ ≪ ν`, for a σ-finite `μ` that has a Lebesgue decomposition with
  respect to `ν`.
* `MeasureTheory.llr_ae_eq_llr_sub_llr`: `llr ρ ν = llr μ ν - llr μ ρ`, `μ`-almost everywhere, when
  `μ ≪ ν` and `μ ≪ ρ`, for σ-finite measures.
* `MeasureTheory.llr_withDensity_ae_eq`: `llr μ (ν.withDensity f) = llr μ ν - log f`,
  `μ`-almost everywhere, when `μ ≪ ν.withDensity f`, for σ-finite `μ`, `ν` and `ν.withDensity f`
  and an almost everywhere measurable `f`.
* `MeasureTheory.llr_add_right_of_mutuallySingular`: `llr μ (ν + ν') = llr μ ν`, `μ`-almost
  everywhere, when `μ ≪ ν` and `μ ⟂ₘ ν'`, for an s-finite `μ` and σ-finite `ν` and `ν'`.
* `MeasureTheory.restrict_setOf_llr_le_le_smul`: the restriction of `μ` to `{x | llr μ ν x ≤ a}` is
  at most `exp a • ν`, when `μ ≪ ν`.
* `MeasureTheory.llr_pi_ae_eq`: `llr (Measure.pi μ) (Measure.pi ν) x = ∑ i, llr (μ i) (ν i) (x i)`
  for `Measure.pi μ`-almost every `x`, when `μ i ≪ ν i` for every `i`.

## Implementation notes

The bound is adapted from the helper `log_toReal_density_facts` of
`EValuesResearch/Results/NumeraireBarronAux.lean` (commit `dd4072f`) in the paper project
`RemyDegenne/evalues_research`, rewritten with Mathlib's log-likelihood ratio. The change of
reference `llr_withDensity_ae_eq` is extracted from the proof of
`ProbabilityTheory.klIntegral_withDensity_prod_rpow`, adapted from the same paper project at
commit `83205cb` (see `LMLExplore/EValues/BipolarRate/Saturation.lean` for its sources).
`restrict_setOf_llr_le_le_smul` and `llr_pi_ae_eq` are extracted from the lemma
`restrict_pi_le_smul_pi` of
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/ChangeOfMeasure.lean` in the same project
at commit `6db2ef6`.
-/

public section

open Real
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- **The mean of the absolute value of a log-likelihood ratio.** For a σ-finite `μ` and a finite
`ν` with `μ ≪ ν` and `llr μ ν` integrable under `μ`, the mean of `|llr μ ν|` under `μ` is at most
the mean of `llr μ ν` plus twice the mass of `ν`: the negative part of `llr μ ν` is the positive
part of `log (dν/dμ)`, which is at most `dν/dμ`. -/
theorem integral_abs_llr_le [SigmaFinite μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (h_int : Integrable (llr μ ν) μ) :
    ∫ x, |llr μ ν x| ∂μ ≤ ∫ x, llr μ ν x ∂μ + 2 * ν.real Set.univ := by
  have hpt : ∀ᵐ x ∂μ, |llr μ ν x| ≤ llr μ ν x + 2 * (ν.rnDeriv μ x).toReal := by
    filter_upwards [neg_llr hμν] with x hx
    have h0 : 0 ≤ (ν.rnDeriv μ x).toReal := ENNReal.toReal_nonneg
    have h1 : -llr μ ν x ≤ (ν.rnDeriv μ x).toReal := by
      rw [← Pi.neg_apply, hx]
      exact log_le_self h0
    rcases le_total 0 (llr μ ν x) with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith
  have hint : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  calc ∫ x, |llr μ ν x| ∂μ
  _ ≤ ∫ x, llr μ ν x + 2 * (ν.rnDeriv μ x).toReal ∂μ :=
    integral_mono_ae h_int.abs (h_int.add (hint.const_mul 2)) hpt
  _ = ∫ x, llr μ ν x ∂μ + 2 * ∫ x, (ν.rnDeriv μ x).toReal ∂μ := by
    rw [integral_add h_int (hint.const_mul 2), integral_const_mul]
  _ ≤ ∫ x, llr μ ν x ∂μ + 2 * ν.real Set.univ := by
    rw [Measure.integral_toReal_rnDeriv']
    have : 0 ≤ (ν.singularPart μ).real Set.univ := measureReal_nonneg
    linarith

/-- **The log-likelihood ratio is antitone in the reference measure.** For `μ ≪ ν ≤ ν'` with a
σ-finite measure `ν'` with respect to which `μ` has a Lebesgue decomposition (always, for an
s-finite `μ`), `llr μ ν'` is `μ`-almost everywhere at most `llr μ ν`. -/
theorem llr_anti_right {ν' : Measure α} [μ.HaveLebesgueDecomposition ν'] [SigmaFinite ν']
    (hμν : μ ≪ ν) (h : ν ≤ ν') : llr μ ν' ≤ᵐ[μ] llr μ ν := by
  have : SigmaFinite ν := Measure.sigmaFinite_of_le ν' h
  have hμν' : μ ≪ ν' := hμν.trans h.absolutelyContinuous
  filter_upwards [hμν.ae_le (Measure.rnDeriv_eq_div' (μ := μ) h.absolutelyContinuous),
    hμν.ae_le (Measure.rnDeriv_anti_right (μ := μ) h),
    hμν'.ae_le (Measure.rnDeriv_ne_top ν ν'),
    hμν.ae_le (Measure.rnDeriv_pos h.absolutelyContinuous),
    Measure.rnDeriv_pos hμν'] with x h_div h_le hd_top hd0 h0
  simp only [llr_def]
  rcases eq_or_ne (μ.rnDeriv ν' x) ∞ with h_top | h_top
  · -- both densities are infinite, and both log-likelihood ratios are `0`
    rw [h_div, h_top, ENNReal.top_div_of_ne_top hd_top]
  · have h_top' : μ.rnDeriv ν x ≠ ∞ := by
      rw [h_div]
      exact ENNReal.div_ne_top h_top hd0.ne'
    exact log_le_log (ENNReal.toReal_pos h0.ne' h_top) (ENNReal.toReal_mono h_top' h_le)

/-- For a finite measure `ν` with `μ ≪ ν` and with respect to which `μ` has a Lebesgue decomposition
(always, for an s-finite `μ`), the log-likelihood ratio `llr μ ν` is integrable under `μ` as soon as
it is `μ`-almost everywhere at most an integrable function. -/
theorem integrable_llr_of_ae_le [μ.HaveLebesgueDecomposition ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {f : α → ℝ} (hf : Integrable f μ) (h : llr μ ν ≤ᵐ[μ] f) : Integrable (llr μ ν) μ := by
  -- `llr μ ν` is at least minus the inverse of the density, of mean at most the mass of `ν`
  have h_inv : Integrable (fun x ↦ (μ.rnDeriv ν x)⁻¹.toReal) μ := by
    refine integrable_toReal_of_lintegral_ne_top (by fun_prop) ?_
    rw [← lintegral_rnDeriv_mul hμν (by fun_prop)]
    refine ne_top_of_le_ne_top (measure_ne_top ν Set.univ) ?_
    rw [← lintegral_one]
    exact lintegral_mono fun x ↦ ENNReal.mul_inv_le_one _
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable (.of_forall fun x ↦ ?_) h
    h_inv.neg hf
  have h_log := log_le_self (ENNReal.toReal_nonneg (a := (μ.rnDeriv ν x)⁻¹))
  rw [ENNReal.toReal_inv, log_inv] at h_log
  simp only [Pi.neg_apply, llr_def, ENNReal.toReal_inv]
  linarith

/-- For `μ ≪ ν`, the log-likelihood ratio `llr μ ν`, as an extended real, is `μ`-almost everywhere
the extended logarithm of the Radon-Nikodym derivative `μ.rnDeriv ν`. -/
theorem coe_llr_ae_eq_log_rnDeriv [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν) :
    (fun x ↦ (llr μ ν x : EReal)) =ᵐ[μ] fun x ↦ ENNReal.log (μ.rnDeriv ν x) := by
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x h0 htop
  rw [ENNReal.log_pos_real h0.ne' htop.ne, llr_def]

/-- For σ-finite measures with `μ ≪ ν` and `μ ≪ ρ`, the log-likelihood ratio `llr ρ ν` is
`μ`-almost everywhere the difference of `llr μ ν` and `llr μ ρ`. -/
theorem llr_ae_eq_llr_sub_llr {ρ : Measure α} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμν : μ ≪ ν) (hμρ : μ ≪ ρ) : llr ρ ν =ᵐ[μ] fun x ↦ llr μ ν x - llr μ ρ x := by
  filter_upwards [TauCeti.llr_add_llr hμρ hμν] with x hx
  rw [← hx, Pi.add_apply, add_sub_cancel_left]

/-- **The log-likelihood ratio against a measure with a density.** If `μ ≪ ν.withDensity f`,
then `llr μ (ν.withDensity f) = llr μ ν - log f`, `μ`-almost everywhere: by the chain rule
`TauCeti.llr_add_llr`, the log-likelihood ratio against `ν` is that against `ν.withDensity f`
plus `llr (ν.withDensity f) ν`, and the latter is `log f` (`Measure.rnDeriv_withDensity₀`). -/
theorem llr_withDensity_ae_eq [SigmaFinite μ] [SigmaFinite ν] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) [SigmaFinite (ν.withDensity f)] (hμf : μ ≪ ν.withDensity f) :
    llr μ (ν.withDensity f) =ᵐ[μ] fun x ↦ llr μ ν x - log (f x).toReal := by
  have hμν : μ ≪ ν := hμf.trans (withDensity_absolutelyContinuous _ _)
  filter_upwards [TauCeti.llr_add_llr hμf hμν,
    hμν.ae_le (Measure.rnDeriv_withDensity₀ ν hf)] with x h1 h2
  rw [← h1, Pi.add_apply, llr_def (ν.withDensity f)]
  beta_reduce
  rw [h2]
  ring

/-- For an s-finite measure `μ` and σ-finite measures `ν` and `ν'` with `μ ≪ ν` and `μ ⟂ₘ ν'`, the
log-likelihood ratios of `μ` against `ν + ν'` and against `ν` are equal `μ`-almost everywhere. -/
theorem llr_add_right_of_mutuallySingular {ν' : Measure α} [SFinite μ] [SigmaFinite ν]
    [SigmaFinite ν'] (hμν : μ ≪ ν) (hμν' : μ ⟂ₘ ν') : llr μ (ν + ν') =ᵐ[μ] llr μ ν := by
  filter_upwards [Measure.rnDeriv_add_right_of_mutuallySingular_left hμν hμν'] with x hx
  simp only [llr_def, hx]

/-- **Change of measure where the log-likelihood ratio is bounded.** If `μ ≪ ν`, the restriction of
`μ` to the set where `llr μ ν` is at most `a` is at most `exp a • ν`. -/
theorem restrict_setOf_llr_le_le_smul [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν]
    (hμν : μ ≪ ν) (a : ℝ) :
    μ.restrict {x | llr μ ν x ≤ a} ≤ ENNReal.ofReal (exp a) • ν := by
  refine (Measure.restrict_mono_ae ?_).trans (Measure.restrict_setOf_rnDeriv_le_le_smul hμν _)
  filter_upwards [hμν.ae_le (Measure.rnDeriv_ne_top μ ν)] with x hx hxs
  rw [← ENNReal.ofReal_toReal hx]
  exact ENNReal.ofReal_le_ofReal ((le_exp_log _).trans (exp_le_exp.2 hxs))

/-- **The log-likelihood ratio of two products is the sum of the log-likelihood ratios of the
factors**: for σ-finite measures `μ i ≪ ν i` indexed by a finite type,
`llr (Measure.pi μ) (Measure.pi ν) x = ∑ i, llr (μ i) (ν i) (x i)` for `Measure.pi μ`-almost
every `x`. -/
theorem llr_pi_ae_eq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ ν : (i : ι) → Measure (X i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (hμν : ∀ i, μ i ≪ ν i) :
    llr (Measure.pi μ) (Measure.pi ν) =ᵐ[Measure.pi μ] fun x ↦ ∑ i, llr (μ i) (ν i) (x i) := by
  have hne (i : ι) : ∀ᵐ x ∂μ i, ((μ i).rnDeriv (ν i) x).toReal ≠ 0 :=
    (Measure.ae_toReal_rnDeriv_pos .rfl (hμν i)).mono fun _ hx ↦ hx.ne'
  filter_upwards [
    (Measure.AbsolutelyContinuous.pi' hμν).ae_le (Measure.rnDeriv_pi (μ := μ) (ν := ν)),
    Measure.ae_pi_of_ae hne] with x hx h0
  simp only [llr_def]
  rw [hx, ENNReal.toReal_prod, log_prod fun i _ ↦ h0 i]

end MeasureTheory
