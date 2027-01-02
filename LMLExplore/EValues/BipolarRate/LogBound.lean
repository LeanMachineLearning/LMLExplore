/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.EValues.EProcess.LogBound
import LMLExplore.EValues.BipolarRate.Design.Saturation.Algorithm
import LMLExplore.EValues.BipolarRate.RateFormula
import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic
import LMLExplore.SequentialLearning.Algorithm

/-!
# One random walk bounds all the e-processes and all the tests of an i.i.d. null

Let `S₁` be a null of probability measures on an arbitrary measurable space `𝓧`, and `Q₁` a
probability measure. The observations are the coordinates of `ℕ → 𝓧`, with the filtration
`Filtration.piLT`, so that time `n` has seen `n` observations. Let `R` be a member of the i.i.d.
saturation of `S₁` with `Q₁ ≪ R`. The random walk `Ξ n = ∑ i < n, llr Q₁ R (x i)` of the
log-likelihood ratios of `Q₁` against `R` is, under the i.i.d. law of `Q₁`, a log-bound of the
e-processes for the i.i.d. null `iidNull S₁` (`ProbabilityTheory.IsEProcessLogBound`): for every
stopping time `τ` and every e-variable `Y` at `τ` for this null,
`∫⁻ x in {τ ≠ ⊤}, Y x * exp (-Ξ (τ x) x) ≤ 1`.

If the bipolar rate `d = bipolarRate Q₁ S₁` is finite, some member `R` of the saturation satisfies
`klIntegral Q₁ R = d`, and then `Q₁ ≪ R` and the increments of the walk are integrable under `Q₁`,
with mean `d`. So one random walk with drift `d`, which depends neither on the e-process nor on the
test, bounds the evidence that any method collects against the null [EVR26, Note 58, Section 6]:
* for every e-process `W` for the null and every `η`, the probability that
  `log (W n) ≥ Ξ n + log (1 / η)` for some `n` is at most `η`
  (`ProbabilityTheory.IsEProcessLogBound.measure_exists_add_log_inv_le_log_le`);
* for every level-`β` sequential test `τ` of the null and every `η`, the probability that `τ` is
  finite with `Ξ τ ≤ log (η / β)` is at most `η`
  (`ProbabilityTheory.IsEProcessLogBound.measure_stoppedValue_le_log_div_le`).

## Main statements

* `ProbabilityTheory.isEProcessLogBound_sum_llr_of_mem_iidSaturation`: for a member `R` of the
  i.i.d. saturation of a null of probability measures, with `Q₁ ≪ R`, the random walk of the
  log-likelihood ratios is a log-bound of the e-processes for the i.i.d. null, under the i.i.d. law
  of the probability measure `Q₁`.
* `ProbabilityTheory.exists_mem_iidSaturation_isEProcessLogBound_sum_llr`: if the bipolar rate is
  finite, there is such an `R` with integrable log-likelihood ratios, whose mean is the bipolar
  rate.

## Implementation notes

The i.i.d. null is the case of one source of the design saturation: the observations are a run of an
algorithm with one arm (`Learning.isAlgEnvSeq_bandit_const_of_iIndepFun`), to which
`Learning.IsAlgEnvSeq.isEProcessLogBound_sumLLR` applies.

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 6, Proposition 5 and Corollary 6.
-/

public section

open MeasureTheory InformationTheory Set

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {R : Measure 𝓧}

/-- **The random walks of the i.i.d. saturation are log-bounds of the e-processes** [EVR26, Note 58,
Corollary 6, for one source]. Let `R` be in the i.i.d. saturation of a null `S₁` of probability
measures, and `Q₁` a probability measure with `Q₁ ≪ R`. Under the i.i.d. law of `Q₁`, the random
walk `n ↦ ∑ i < n, llr Q₁ R (x i)` is a log-bound of the e-processes for the i.i.d. null of `S₁` and
the filtration `Filtration.piLT` of the observations. -/
theorem isEProcessLogBound_sum_llr_of_mem_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hR : R ∈ iidSaturation S₁) (hQR : Q₁ ≪ R) :
    IsEProcessLogBound (fun n (x : ℕ → 𝓧) ↦ ∑ i ∈ Finset.range n, llr Q₁ R (x i)) Filtration.piLT
      (iidNull S₁) (Measure.infinitePi fun _ : ℕ ↦ Q₁) := by
  -- the observations are a run against the bandit with one arm
  have hrun (P : Measure 𝓧) [IsProbabilityMeasure P] :=
    Learning.isAlgEnvSeq_bandit_const_of_iIndepFun (Learning.Algorithm.const (Measure.dirac ()))
      (Q := P) (fun n ↦ measurable_pi_apply n) (hasLaw_eval_infinitePi fun _ : ℕ ↦ P)
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ x ↦ x) fun _ ↦ measurable_id)
  have h := (hrun Q₁).isEProcessLogBound_sumLLR (Λ := Kernel.const Unit '' S₁)
    (S := Kernel.const Unit R) (𝒬 := iidNull S₁) ?_ ?_ (fun _ ↦ by simpa using hQR) ?_
  · simp only [funext₂ (Learning.sumLLR_def _ _ _ _), Kernel.const_apply] at h
    -- the filtration of the run contains the one of the observations
    refine h.anti_filtration (fun n ↦ ?_) fun n ↦ Finset.measurable_fun_sum _ fun i hi ↦
      (measurable_llr Q₁ R).comp (Filtration.measurable_piLT_apply (Finset.mem_range.1 hi))
    rw [Filtration.piLT_apply]
    exact iSup₂_le fun i hi ↦
      ((hrun Q₁).measurable_feedback_filtrationAction_of_lt hi).comap_le
  · rintro _ ⟨P, hP, rfl⟩
    have := hS₁ P hP
    infer_instance
  · simpa [image_image] using const_mem_designSaturation_iff.2 hR
  · rintro _ _ ⟨P, hP, rfl⟩
    have := hS₁ P hP
    exact ⟨_, infinitePi_mem_iidNull hP, inferInstance, hrun P⟩

/-- **One random walk bounds all the e-processes and all the tests** [EVR26, Note 58, Corollary 6,
for one source]. Let `S₁` be a null of probability measures and `Q₁` a probability measure, with a
finite bipolar rate `d = bipolarRate Q₁ S₁`. There is a member `R` of the i.i.d. saturation of `S₁`
with `Q₁ ≪ R`, such that `llr Q₁ R` is integrable under `Q₁` with mean `d`, and such that, under the
i.i.d. law of `Q₁`, the random walk `n ↦ ∑ i < n, llr Q₁ R (x i)` is a log-bound of the e-processes
for the i.i.d. null of `S₁`: it bounds the logarithms of all the e-processes and the times of
rejection of all the sequential tests, by
`ProbabilityTheory.IsEProcessLogBound.measure_exists_add_log_inv_le_log_le` and
`ProbabilityTheory.IsEProcessLogBound.measure_stoppedValue_le_log_div_le`. -/
theorem exists_mem_iidSaturation_isEProcessLogBound_sum_llr (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    ∃ R ∈ iidSaturation S₁, Q₁ ≪ R ∧ Integrable (llr Q₁ R) Q₁ ∧
      ((∫ x, llr Q₁ R x ∂Q₁ : ℝ) : EReal) = bipolarRate Q₁ S₁ ∧
      IsEProcessLogBound (fun n (x : ℕ → 𝓧) ↦ ∑ i ∈ Finset.range n, llr Q₁ R (x i))
        Filtration.piLT (iidNull S₁) (Measure.infinitePi fun _ : ℕ ↦ Q₁) := by
  obtain ⟨R, hR, hRd⟩ := exists_mem_iidSaturation_klIntegral_eq_bipolarRate Q₁
    fun P hP ↦ (hS₁ P hP).measure_univ.le
  have hR_top : klIntegral Q₁ R ≠ ⊤ := hRd ▸ hd
  have hQR := absolutelyContinuous_of_klIntegral_ne_top hR_top
  have h_int := integrable_llr_of_klIntegral_ne_top hR_top
  exact ⟨R, hR, hQR, h_int, by rw [← hRd, klIntegral_of_ac_of_integrable hQR h_int],
    isEProcessLogBound_sum_llr_of_mem_iidSaturation Q₁ hS₁ hR hQR⟩

end ProbabilityTheory
