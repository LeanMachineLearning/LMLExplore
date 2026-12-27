/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.Environments.SeededBandit
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import LMLExplore.Probability.Kernel.TotalVariation
import LMLExplore.SequentialLearning.Algorithm
import Statlib.Divergence.TotalVariation

/-!
# Laws of the histories in two environments that are close in total variation

The history of `n + 1` rounds is the history of `n` rounds followed by one round, whose law given
the past is the kernel `Learning.stepKernel`. So the total variation distance between the laws of
the histories of `n` rounds of two algorithms, each in an environment, is at most the sum over the
rounds of bounds on the distances between the laws of one round given the past. For one algorithm
in two bandits whose arms have laws at distance at most `ε`, this gives the bound `n * ε`.

The bounds that compare two environments through relative entropies, such as Pinsker's inequality
(`LMLExplore/SequentialLearning/Pinsker.lean`), need a finite relative entropy in the direction
used. For an arm with law `Q` in one bandit and `Q[|sᶜ]` in the other, with `0 < Q s < 1`, the
relative entropy of `Q` with respect to `Q[|sᶜ]` is infinite, and the other one, which is finite,
only gives a bound of order `√(n * Q s)` when `Q s` is small. The bound of this file is
`2 * n * Q s`, by `ProbabilityTheory.tvDist_cond_compl`.

## Main statements

* `Learning.IsAlgEnvSeq.tvDist_map_history_le_sum`: the general bound, for two algorithms in two
  environments.
* `Learning.IsAlgEnvSeq.tvDist_map_history_le_mul_of_forall_feedback`: one algorithm in two
  environments with the same observations and close feedbacks.
* `Learning.IsAlgEnvSeq.tvDist_map_history_seededBandit_le_mul`: one algorithm in two bandits.

## Implementation notes

The distance `MeasureTheory.tvDist` between two probability measures has values in `[0, 2]`: it is
twice the largest difference of the probabilities of an event.

This file is adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/Environments/SeededBandit/TotalVariation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which bounds the means of functions with values
in `[0, 1]`, in bandits with seeds only.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Learning

variable {𝓞 𝓐 𝓨 Ω Ω' : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {O : ℕ → Ω → 𝓞}
  {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {O' : ℕ → Ω' → 𝓞} {A' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨}
  {alg alg' : Algorithm 𝓞 𝓐 𝓨} {env env' : Environment 𝓞 𝓐 𝓨}

/-- **The laws of the first `n` rounds are close in total variation if every round is.** Consider
two algorithms, each in an environment. If, for every round `t` and almost every history of `t`
rounds of the first pair, the laws of the round `t` given this history differ by at most `ε t` in
total variation, then the laws of the histories of `n` rounds differ by at most `∑ t < n, ε t`. -/
theorem IsAlgEnvSeq.tvDist_map_history_le_sum (h : IsAlgEnvSeq O A Y alg env P)
    (h' : IsAlgEnvSeq O' A' Y' alg' env' P') {ε : ℕ → ℝ}
    (hε : ∀ t, ∀ᵐ x ∂P.map (history O A Y t),
      tvDist (stepKernel alg env t x) (stepKernel alg' env' t x) ≤ ε t) (n : ℕ) :
    tvDist (P.map (history O A Y n)) (P'.map (history O' A' Y' n)) ≤ ∑ t ∈ range n, ε t := by
  induction n with
  | zero => simp [history_zero, Measure.map_const]
  | succ n ih =>
    have e := h.map_restrict_history_succ (M := n) .univ
    have e' := h'.map_restrict_history_succ (M := n) .univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at e e'
    rw [e, e', sum_range_succ]
    refine (tvDist_map_le _ _ (by fun_prop)).trans ((tvDist_triangle _
      (P.map (history O A Y n) ⊗ₘ stepKernel alg' env' n) _).trans ?_)
    rw [add_comm]
    exact add_le_add ((tvDist_compProd_left_le _).trans ih)
      ((tvDist_compProd_right_le (hε n)).trans_eq (by simp))

/-- One round of an algorithm in two environments with the same law of the observation given the
past: if the laws of the feedback given the past, the observation and the action differ by at most
`ε` in total variation, then so do the laws of the round given the past. -/
lemma tvDist_stepKernel_le (alg : Algorithm 𝓞 𝓐 𝓨) {t : ℕ} (hobs : env.obs t = env'.obs t)
    {x : Hist 𝓞 𝓐 𝓨 t} {ε : ℝ}
    (hε : ∀ o a, tvDist (env.feedback t ((x, o), a)) (env'.feedback t ((x, o), a)) ≤ ε) :
    tvDist (stepKernel alg env t x) (stepKernel alg env' t x) ≤ ε := by
  rw [stepKernel_def, stepKernel_def, hobs, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.compProd_apply_eq_compProd_sectR]
  refine (tvDist_compProd_right_le (ε := ε) (ae_of_all _ fun o ↦ ?_)).trans_eq (by simp)
  rw [Kernel.sectR_apply, Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.compProd_apply_eq_compProd_sectR]
  refine (tvDist_compProd_right_le (ε := ε) (ae_of_all _ fun a ↦ ?_)).trans_eq (by simp)
  simpa only [Kernel.sectR_apply] using hε o a

/-- **An algorithm in two environments with close feedbacks.** If two environments have the same
laws of the observations given the past, and laws of the feedbacks that differ by at most `ε` in
total variation, then the laws of the first `n` rounds of an algorithm in these environments differ
by at most `n * ε`. -/
theorem IsAlgEnvSeq.tvDist_map_history_le_mul_of_forall_feedback
    (h : IsAlgEnvSeq O A Y alg env P) (h' : IsAlgEnvSeq O' A' Y' alg env' P')
    (hobs : ∀ t, env.obs t = env'.obs t) {ε : ℝ}
    (hε : ∀ t x, tvDist (env.feedback t x) (env'.feedback t x) ≤ ε) (n : ℕ) :
    tvDist (P.map (history O A Y n)) (P'.map (history O' A' Y' n)) ≤ n * ε := by
  simpa using h.tvDist_map_history_le_sum h' (ε := fun _ ↦ ε)
    (fun t ↦ ae_of_all _ fun x ↦ tvDist_stepKernel_le alg (hobs t) fun o a ↦ hε t _) n

/-- **A bandit algorithm in two bandits that are close in total variation.** If the laws of every
arm in two stochastic bandits with seeds differ by at most `ε` in total variation, then the laws of
the first `n` rounds of an algorithm in these bandits differ by at most `n * ε`. -/
theorem IsAlgEnvSeq.tvDist_map_history_seededBandit_le_mul {π : Measure 𝓞} [IsProbabilityMeasure π]
    {ν ν' : Kernel 𝓐 𝓨} [IsMarkovKernel ν] [IsMarkovKernel ν']
    (h : IsAlgEnvSeq O A Y alg (Environment.seededBandit π ν) P)
    (h' : IsAlgEnvSeq O' A' Y' alg (Environment.seededBandit π ν') P') {ε : ℝ}
    (hε : ∀ a, tvDist (ν a) (ν' a) ≤ ε) (n : ℕ) :
    tvDist (P.map (history O A Y n)) (P'.map (history O' A' Y' n)) ≤ n * ε :=
  h.tvDist_map_history_le_mul_of_forall_feedback h'
    (fun t ↦ by simp only [obs_seededBandit])
    (fun t x ↦ by simpa only [feedback_seededBandit, Kernel.prodMkLeft_apply] using hε _) n

end Learning
