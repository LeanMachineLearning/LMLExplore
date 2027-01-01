/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Stopping
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.SequentialLearning.Wald

/-!
# Wald's identity for one action in the array model

In the array model of a seed rule `R` (`LMLExplore.Bandits.SeedRule`), the feedbacks of the action
`a` that a run has read before round `t` are the first `N_a(t)` entries `ω.2 0 a, ω.2 1 a, …` of the
row of `a`, where `N_a(t)` is the number of rounds before `t` that play `a`. Let `τ` be an almost
surely finite stopping time of the filtration of the run
(`LMLExplore.Bandits.SeedRule.runFiltration`), a stopping rule that may use the seeds. *Wald's
identity* states that the sum of a function `f` over the feedbacks of `a` read by the time `τ` has
expectation `𝔼[N_a(τ)] ∫ f dν_a`, although the number of these feedbacks depends on their values. It
is stated for countably many actions with measurable singletons, for `f ≥ 0` without any assumption
on the means, and for integrable `f` with values in a normed space when `𝔼[N_a(τ)]` is finite, as
when `τ` has a finite mean.

## Main statements

* `LMLExplore.Bandits.SeedRule.lintegral_sum_range_pullCount`:
  `𝔼[∑ i < N_a(τ), f (ω.2 i a)] = 𝔼[N_a(τ)] ∫ f dν_a` for `f` with values in `ℝ≥0∞`,
  a.e.-measurable for `ν a`.
* `LMLExplore.Bandits.SeedRule.integrable_sum_range_pullCount`,
  `LMLExplore.Bandits.SeedRule.integral_sum_range_pullCount`: for a `ν a`-integrable `f` with values
  in a normed space, if `𝔼[N_a(τ)]` is finite, the sum is integrable and its Bochner integral is
  `𝔼[N_a(τ)] • ∫ f dν_a`.

## Implementation notes

The three statements are the case of the array model of Wald's identity for one action,
`Learning.lintegral_sumRewards_comp_eq_mul`, `Learning.integrable_sumRewards_comp` and
`Learning.integral_sumRewards_comp_eq_smul`, which hold for every filtration given which the
feedback has a known conditional law.

They are adapted from `EValuesResearch/ForLMLExplore/Bandits/ArrayModel/Wald.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are stated for finitely many sources,
real-valued integrable `f`, and stopping times of finite mean.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧} [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {R : SeedRule 𝓤 𝓢 α 𝓧} {ρ : Measure 𝓤} [IsProbabilityMeasure ρ]
  {ν : Kernel α 𝓧} [IsMarkovKernel ν] {τ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → WithTop ℕ} {a : α}

omit [Countable α] [MeasurableSingletonClass α] [IsProbabilityMeasure ρ] [IsMarkovKernel ν] in
/-- At an almost surely finite time, the sum of `f` over the feedbacks of `a` read by that time
is the sum of its rewards for the feedbacks `f (R.feedback t)`. -/
private lemma ae_sumRewards_eq_sum_range {M : Type*} [AddCommMonoid M]
    (hτ_top : ∀ᵐ ω ∂arrayLaw ρ ν, τ ω ≠ ⊤) (f : 𝓧 → M) :
    ∀ᵐ ω ∂arrayLaw ρ ν,
      sumRewards R.action (fun t ω ↦ f (R.feedback t ω)) a (ENat.toNat (τ ω)) ω =
        ∑ i ∈ range (pullCount R.action a (τ ω).untopA ω), f (ω.2 i a) := by
  filter_upwards [hτ_top] with ω hω
  rw [WithTop.untopA_eq_toNat hω, sum_range_pullCount_action, sumRewards]

omit [Countable α] [MeasurableSingletonClass α] [IsProbabilityMeasure ρ] [IsMarkovKernel ν] in
private lemma ae_pullCount_toNat_eq (hτ_top : ∀ᵐ ω ∂arrayLaw ρ ν, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂arrayLaw ρ ν, pullCount R.action a (ENat.toNat (τ ω)) ω =
      pullCount R.action a (τ ω).untopA ω := by
  filter_upwards [hτ_top] with ω hω
  rw [WithTop.untopA_eq_toNat hω]

private lemma measurableSet_action_preimage_runFiltration (R : SeedRule 𝓤 𝓢 α 𝓧) (a : α) (t : ℕ) :
    MeasurableSet[R.runFiltration t] (R.action t ⁻¹' {a}) :=
  R.measurable_action_runFiltration le_rfl (measurableSet_singleton a)

/-- **Wald's identity for one action, in `ℝ≥0∞`.** For an almost surely finite stopping time `τ` of
the filtration of the run and a function `f ≥ 0` that is a.e.-measurable for `ν a`, the sum of `f`
over the feedbacks of the action `a` read by the time `τ` has expectation the expected number of
these feedbacks times the mean of `f` under `ν a`. Both factors may be infinite. -/
theorem lintegral_sum_range_pullCount (hτ : IsStoppingTime R.runFiltration τ)
    (hτ_top : ∀ᵐ ω ∂arrayLaw ρ ν, τ ω ≠ ⊤) {f : 𝓧 → ℝ≥0∞} (hf : AEMeasurable f (ν a)) :
    ∫⁻ ω, ∑ i ∈ range (pullCount R.action a (τ ω).untopA ω), f (ω.2 i a) ∂arrayLaw ρ ν =
      (∫⁻ ω, (pullCount R.action a (τ ω).untopA ω : ℝ≥0∞) ∂arrayLaw ρ ν) *
        ∫⁻ x, f x ∂(ν a) := by
  rw [← lintegral_congr_ae (ae_sumRewards_eq_sum_range hτ_top f),
    ← lintegral_congr_ae ((ae_pullCount_toNat_eq hτ_top).mono fun ω hω ↦ congrArg _ hω)]
  exact lintegral_sumRewards_comp_eq_mul hτ hτ_top
    (R.measurableSet_action_preimage_runFiltration a)
    (fun t ↦ (R.measurable_feedback t).aemeasurable)
    (R.hasCondLaw_feedback_runFiltration ρ ν)
    (fun t ↦ ae_of_all _ fun ω h ↦ congrArg ν h) hf

variable {E : Type*} [NormedAddCommGroup E] {f : 𝓧 → E}

/-- For an almost surely finite stopping time `τ` of the filtration of the run and a
`ν a`-integrable function `f` with values in a normed space, if the expected number of feedbacks
of the action `a` read by the time `τ` is finite, then the sum of `f` over these feedbacks is
integrable. -/
theorem integrable_sum_range_pullCount (hτ : IsStoppingTime R.runFiltration τ)
    (hτ_top : ∀ᵐ ω ∂arrayLaw ρ ν, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount R.action a (τ ω).untopA ω : ℝ≥0∞) ∂arrayLaw ρ ν ≠ ∞)
    (hf : Integrable f (ν a)) :
    Integrable (fun ω ↦ ∑ i ∈ range (pullCount R.action a (τ ω).untopA ω), f (ω.2 i a))
      (arrayLaw ρ ν) := by
  rw [← lintegral_congr_ae ((ae_pullCount_toNat_eq hτ_top).mono fun ω hω ↦ congrArg _ hω)]
    at hτ_int
  exact (integrable_sumRewards_comp hτ hτ_top hτ_int
    (R.measurableSet_action_preimage_runFiltration a)
    (fun t ↦ (R.measurable_feedback t).aemeasurable)
    (R.hasCondLaw_feedback_runFiltration ρ ν)
    (fun t ↦ ae_of_all _ fun ω h ↦ congrArg ν h) hf).congr (ae_sumRewards_eq_sum_range hτ_top f)

/-- **Wald's identity for one action.** For an almost surely finite stopping time `τ` of the
filtration of the run and a `ν a`-integrable function `f` with values in a normed space, if the
expected number of feedbacks of the action `a` read by the time `τ` is finite, as when `τ` has a
finite mean, then the sum of `f` over these feedbacks has expectation this number times the mean
of `f` under `ν a`. -/
theorem integral_sum_range_pullCount [NormedSpace ℝ E]
    (hτ : IsStoppingTime R.runFiltration τ) (hτ_top : ∀ᵐ ω ∂arrayLaw ρ ν, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount R.action a (τ ω).untopA ω : ℝ≥0∞) ∂arrayLaw ρ ν ≠ ∞)
    (hf : Integrable f (ν a)) :
    ∫ ω, ∑ i ∈ range (pullCount R.action a (τ ω).untopA ω), f (ω.2 i a) ∂arrayLaw ρ ν =
      (∫ ω, (pullCount R.action a (τ ω).untopA ω : ℝ) ∂arrayLaw ρ ν) • ∫ x, f x ∂(ν a) := by
  have hN := ae_pullCount_toNat_eq (R := R) (a := a) hτ_top
  rw [← lintegral_congr_ae (hN.mono fun ω hω ↦ congrArg _ hω)] at hτ_int
  rw [← integral_congr_ae (ae_sumRewards_eq_sum_range hτ_top f),
    ← integral_congr_ae (hN.mono fun ω hω ↦ congrArg _ hω)]
  exact integral_sumRewards_comp_eq_smul hτ hτ_top hτ_int
    (R.measurableSet_action_preimage_runFiltration a)
    (fun t ↦ (R.measurable_feedback t).aemeasurable)
    (R.hasCondLaw_feedback_runFiltration ρ ν)
    (fun t ↦ ae_of_all _ fun ω h ↦ congrArg ν h) hf

end LMLExplore.Bandits.SeedRule
