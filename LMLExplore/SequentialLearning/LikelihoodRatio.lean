/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.Probability.Martingale.LikelihoodRatio.Mixture.Basic
import LMLExplore.SequentialLearning.Bandit.Feedback
import LMLExplore.SequentialLearning.Means

/-!
# Likelihood ratio supermartingales along a bandit run

Along a run of any algorithm against a stochastic bandit `ν`, let `z a y` be a function of the
arm and the observation whose exponential has `ν a`-expectation at most `1` for every arm: for
instance the log-likelihood ratio `log (dν' a / dν a)` of another bandit `ν'`. Then
`exp (∑ k < n, z (A k) (Y k))`, the likelihood ratio of the observations so far, is a
supermartingale for the filtration of the history and the next action: given the history and the
action of round `k`, the feedback `Y k` has the conditional law `ν (A k)`, under which
`exp (z (A k) ·)` has mean at most `1`, so that `exp (z (A k) (Y k))` is a conditional e-variable
(`Learning.IsAlgEnvSeq.isCondEVar_comp_action_feedback_bandit`).

**Mixtures.** Let now the density `q l (a, y) ≥ 0` depend also on a parameter `l`, with
`∫⁻ y, q l (a, y) ∂(ν a) ≤ 1`. The mixture `∫⁻ l, ∏ k < n, q l (A k, Y k) ∂ρ` of the likelihood
ratios over an s-finite measure `ρ` on the parameters is, for a probability measure `ρ`, the
likelihood ratio of the Bayesian model with prior `ρ`. It is a supermartingale with values in
`ℝ≥0∞` and initial value `ρ univ`, and Ville's inequality bounds the probability that it ever
reaches `c` by `ρ univ / c`. The same bound holds for the likelihood ratios of the rounds that
follow a round `u`, on an event `F` known when the action of round `u` is chosen, with the factor
`P(F)`: as `F` is arbitrary, it is a bound on the conditional probability given the past. The
densities can vanish or be infinite, and so can the mixture.

This replaces the change of measure of the universal coding argument of [GK16, Appendix C.1] by a
statement about the true measure only; with the Krichevsky–Trofimov prior on Bernoulli means, it
gives the deviation inequality of `SequentialLearning/BernoulliDeviation.lean`.

## Main statements

* `LMLExplore.supermartingale_exp_sum_of_lintegral_exp_le_one`: the likelihood ratio
  `exp (∑ k < n, z (A k) (Y k))` is a supermartingale, under a finite measure `P`.
* `Learning.IsAlgEnvSeq.measure_inter_exists_le_lintegral_prod_le_bandit`: under a finite measure
  `P`, for an s-finite `ρ`, an event `F` known when the action of round `u` is chosen and a level
  `0 < c < ∞`,
  `P(F ∩ {∃ n, c ≤ ∫⁻ l, ∏ k < n, q l (A (u + k), Y (u + k)) ∂ρ}) ≤ ρ univ / c * P(F)`.

## Implementation notes

* The supermartingale of one likelihood ratio is adapted from
  `SequentialLearning/LikelihoodRatio.lean` of the formalization in
  RemyDegenne/Garivier2016Optimal (commit 53ac67e4, directory `ForLMLExplore/`).
* The inequality for mixtures is adapted from
  `EValuesResearch/ForLMLExplore/SequentialLearning/BanditMaximal.lean` in
  `RemyDegenne/evalues_research` at commit `6db2ef6`, where `ρ` is a probability measure and the
  rounds start at `0`. It is a special case of an inequality for any filtration,
  `ProbabilityTheory.measure_inter_exists_le_lintegral_prod_le_of_hasCondLaw`, whose densities can
  depend on the past.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589v2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real

open scoped ENNReal

namespace LMLExplore

variable {𝓐 𝓨 Ω : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {alg : Algorithm Unit 𝓐 𝓨} {ν : Kernel 𝓐 𝓨}
  [IsMarkovKernel ν] {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- **The likelihood ratio supermartingale of a bandit run.** Along a run against the stochastic
bandit `ν`, if `∫ exp (z a y) dν a(y) ≤ 1` for every arm `a`, then
`n ↦ exp (∑ k < n, z (A k) (Y k))` is a supermartingale for the filtration of the history and the
next action. This is the real form of the likelihood ratio of the sequential predictor with the
densities `exp (z (A k) ·)` with respect to the conditional laws `ν (A k)` of the feedbacks. -/
lemma supermartingale_exp_sum_of_lintegral_exp_le_one [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {z : 𝓐 → 𝓨 → ℝ}
    (hz : Measurable (Function.uncurry z))
    (hle : ∀ a, ∫⁻ y, ENNReal.ofReal (exp (z a y)) ∂ν a ≤ 1) :
    Supermartingale (fun n ω ↦ exp (∑ k ∈ range n, z (A k ω) (Y k ω))) h.filtrationAction P :=
  supermartingale_exp_sum_of_isCondEVar
    (fun n ↦ hz.comp (h.measurable_action_feedback_filtrationAction_of_lt n.lt_succ_self))
    fun n ↦ h.isCondEVar_comp_action_feedback_bandit n hz.exp.ennreal_ofReal hle

/-- **Maximal inequality for mixtures of likelihood ratios along a bandit run, given the past.**
Along a run of any algorithm against the stochastic bandit `Environment.bandit ν`, under a finite
measure `P`, let `q l (a, y) ≥ 0` depend measurably on a parameter `l`, on the arm and on the
feedback, and let `ρ` be an s-finite measure on the parameters such that, for every arm `a`,
`∫⁻ y, q l (a, y) ∂(ν a) ≤ 1` for `ρ`-almost every `l`. Then for every event `F` known when the
action of round `u` is chosen and every level `0 < c < ∞`,
`P(F ∩ {∃ n, c ≤ ∫⁻ l, ∏ k < n, q l (A (u + k), Y (u + k)) ∂ρ}) ≤ ρ univ / c * P(F)`. -/
theorem _root_.Learning.IsAlgEnvSeq.measure_inter_exists_le_lintegral_prod_le_bandit
    [IsFiniteMeasure P] {L : Type*} {mL : MeasurableSpace L} {ρ : Measure L} [SFinite ρ]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {q : L → 𝓐 × 𝓨 → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (hq1 : ∀ a, ∀ᵐ l ∂ρ, ∫⁻ y, q l (a, y) ∂(ν a) ≤ 1)
    {u : ℕ} {F : Set Ω} (hF : MeasurableSet[h.filtrationAction u] F) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ∞) :
    P (F ∩ {ω | ∃ n, c ≤ ∫⁻ l, ∏ k ∈ range n, q l (A (u + k) ω, Y (u + k) ω) ∂ρ}) ≤
      ρ Set.univ / c * P F := by
  refine measure_inter_exists_le_lintegral_prod_le_of_hasCondLaw (X := Y)
    (κ := fun k ω ↦ ν (A k ω)) (q := fun l k ω y ↦ q l (A k ω, y))
    (fun k _ ↦ h.measurable_feedback_filtrationAction_of_lt k.lt_succ_self) (fun k _ ↦ ?_)
    (fun k _ ↦ by simpa only [Environment.feedbackKernel_bandit] using h.hasCondLaw_feedback k)
    (fun k _ ↦ ae_of_all _ fun ω ↦ hq1 (A k ω)) hF hc0 hc
  exact hq.comp (measurable_fst.prodMk (((h.adapted_action_filtrationAction k).comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

end LMLExplore
